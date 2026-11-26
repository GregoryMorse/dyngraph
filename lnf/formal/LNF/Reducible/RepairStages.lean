module

public import LNF.Reducible.RepairOverlay

public section

/-! Total candidate-processing prefix of repair, in the source's supplied
order. This proves overlay safety through every actual completed step.
Candidate construction, order commutation and oracle agreement remain the
separate obligations needed to close the complete rehangRepair algorithm. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def repairStages (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) :
    (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay → Option (Overlay V)
  | [], overlay, _ => some overlay
  | h :: rest, overlay, proper =>
    if I.vertices.any (repairSeeds I headers overlay proper h) then
      match _collected : collectValidate (dynamicCollection I headers overlay proper h (repairSeeds I headers overlay proper h)) with
      | none => none
      | some body => repairStages I registered headers rest (writeBody overlay h body)
          (dynamic_collect_preserves_proper I registered headers overlay proper h _collected)
    else repairStages I registered headers rest overlay proper

theorem repairStages_rejected (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (h : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper h) = true)
    (rejected : collectValidate (dynamicCollection I headers overlay proper h (repairSeeds I headers overlay proper h)) = none) :
    repairStages I registered headers (h :: rest) overlay proper = none := by
  rw [repairStages]
  simp only [if_pos seeded]
  split
  · rfl
  · rename_i body collected
    rw [rejected] at collected
    contradiction

theorem repairStages_collected (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (h : V) (rest : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (seeded : I.vertices.any (repairSeeds I headers overlay proper h) = true) (body : List V)
    (collected : collectValidate (dynamicCollection I headers overlay proper h (repairSeeds I headers overlay proper h)) = some body) :
    repairStages I registered headers (h :: rest) overlay proper =
      repairStages I registered headers rest (writeBody overlay h body)
        (dynamic_collect_preserves_proper I registered headers overlay proper h collected) := by
  rw [repairStages]
  simp only [if_pos seeded]
  split
  · rename_i rejected
    rw [collected] at rejected
    contradiction
  · rename_i other otherRun
    have same := Option.some.inj (otherRun.symm.trans collected)
    subst other
    rfl

theorem repairStages_overlay_invariant (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (affected candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (certified : AffectedTargetsCertified headers affected overlay)
    (prepared : PreparedOverlay overlay) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    ProperEffective I.jungle headers result ∧ AffectedTargetsCertified headers affected result ∧ PreparedOverlay result := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨proper, certified, prepared⟩
  | cons h rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper h) = true
    · cases collected : collectValidate (dynamicCollection I headers overlay proper h (repairSeeds I headers overlay proper h)) with
      | none =>
        rw [repairStages_rejected I registered headers h rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have next := repair_collect_overlay_invariant I registered headers affected overlay proper certified prepared h collected
        have continued : repairStages I registered headers rest (writeBody overlay h body)
            (dynamic_collect_preserves_proper I registered headers overlay proper h collected) = some result := by
          rwa [repairStages_collected I registered headers h rest overlay proper seeded body collected] at success
        exact ih _ next.1 next.2.1 next.2.2 continued
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper certified prepared continued

/-- Source-order stage safety begins at the actual clear pass, not an assumed repaired forest. -/
theorem cleared_repairStages_overlay_invariant (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved affected candidates : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∀ result, repairStages current registered state.headers candidates overlay proper = some result →
      ProperEffective current.jungle state.headers result ∧
      AffectedTargetsCertified state.headers affected result ∧ PreparedOverlay result := by
  dsimp
  intro result success
  apply repairStages_overlay_invariant current registered state.headers affected candidates _ _ _ _ success
  · exact clearing_targets_certified old.jungle current.jungle state.headers _
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
  · exact clearing_prepared old.jungle current.jungle state.headers _ old.vertices moved affected

end LNF.Reducible