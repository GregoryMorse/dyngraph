module

public import LNF.Reducible.InsertionNoSourceLoopRecompute

public section

/-!
Complete source and later families at the ACTUAL final repair result in the
no-source-loop case. The whole recomputation keeps the source family exact;
the derived source-first walk skips source, and its real strict parent tail
preserves these later families. HU and a current static oracle are not inputs.
Earlier/enclosing-family completeness and full insertion invariants remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The ENTIRE actual successful stage sequence has source and EVERY
later family equal to their current natural families in the no-source-loop
case. Both phase runs, the skipped source stage, and the final source/later
frames are derived from whole success. No current HU or oracle is input. -/
theorem insertion_no_source_loop_rehangStages_source_later_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    (∀ v, TransitiveMembers (effectiveHeaders state.headers result.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers result.heads) source := by
  have certificate := insertion_no_source_loop_rehangStages_recompute_source_noop old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single noSourceLoop success
  dsimp only at certificate
  obtain ⟨prepared, preparedProper, _, _, _, tailRun, sourceExact, laterExact, _⟩ := certificate
  let walkTail := freshAncestors current.jungle (current.jungle.parent source) [source]
  have earlier : ∀ head, head ∈ walkTail → current.jungle.pre (some head) < current.jungle.pre (some source) :=
    fun head included => insertion_reattachment_tail_pre current.jungle source head included
  have sourceFrame := repairStages_later_family_frame current registered state.headers source walkTail
    prepared preparedProper earlier tailRun
  refine ⟨fun v => (sourceFrame v).symm.trans (sourceExact v), ?_⟩
  intro inner v later
  have frame := repairStages_later_family_frame current registered state.headers inner walkTail prepared preparedProper
    (fun head included => Nat.lt_trans (earlier head included) later) tailRun
  exact (frame v).symm.trans (laterExact inner v later)

/-- The returned LITERAL repair payload has the entire source/current
natural family and all later families exact in this case, without current
HU or a supplied accepted oracle. Its actual stage execution is derived. -/
theorem insertion_no_source_loop_rehangRepair_source_later_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    (∀ v, TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers result.overlay.heads) source := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_no_source_loop_rehangStages_source_later_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single noSourceLoop executed

end LNF.Reducible
