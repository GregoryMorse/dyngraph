module

public import LNF.Reducible.InsertionPrefixAnchors
import LNF.Reducible.CaptureFamilies

public section

/-!
All-family retention at the ACTUAL first insertion suffix stage.
Anchors are derived at the executed prefix, and full suffix success derives
its literal first-step result. Subsequent steps and entry closure remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Real validated captures preserve every old family whenever each earlier
family containing a captured representative also contains the capture head.
No nonback-boundary or wanted updated family is substituted for the anchor. -/
theorem repair_collect_members_mono_of_anchor (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (head : V) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body)
    (anchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
      key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders headers overlay.heads) outer head)
    (outer v : V) (member : TransitiveMembers (effectiveHeaders headers overlay.heads) outer v) :
    TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
  have oldStrict := properEffective_strict I.jungle headers overlay proper
  have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
  have newStrict := properEffective_strict I.jungle headers (writeBody overlay head body) nextProper
  have writes := writeBody_effective_headers headers overlay head body
  by_cases same : outer = head
  · subst outer
    exact body_write_keeps_members _ _ head body writes member
  · by_cases earlier : I.jungle.pre (some outer) < I.jungle.pre (some head)
    · have keptHead : ∀ key, key ∈ body → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
          TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer head := by
        intro key included oldMember
        have nested := anchors outer key earlier included oldMember
        exact body_write_earlier_members I.jungle _ _ head body writes oldStrict newStrict outer head nested (Nat.le_refl _)
      induction member with
      | @direct target edge =>
        by_cases included : target ∈ body
        · exact TransitiveMembers.inner (keptHead target included (TransitiveMembers.direct edge))
            (by rw [HeaderEdge, writes, if_pos included])
        · exact TransitiveMembers.direct (by rw [HeaderEdge, writes, if_neg included]; exact edge)
      | @inner parent target previous edge ih =>
        by_cases included : target ∈ body
        · exact TransitiveMembers.inner (keptHead target included (TransitiveMembers.inner previous edge))
            (by rw [HeaderEdge, writes, if_pos included])
        · exact TransitiveMembers.inner ih (by rw [HeaderEdge, writes, if_neg included]; exact edge)
    · have unequal : I.jungle.pre (some outer) ≠ I.jungle.pre (some head) := by
        intro equal
        exact same (Option.some.inj (I.jungle.pre_injective _ _ equal))
      have later : I.jungle.pre (some head) < I.jungle.pre (some outer) := by omega
      exact (dynamic_collect_later_members_frame I registered headers overlay proper head outer collected later v).mp member
/-- An actual successful singleton repair stage preserves EVERY transitive
family under natural capture anchors. The literal seed/no-seed and validation
branches derive the body and updated overlay used in the conclusion. -/
theorem repair_step_members_mono_of_anchor (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head : V)
    (anchors : ∀ outer key, I.jungle.pre (some outer) < I.jungle.pre (some head) →
      NaturalMembers I head key → TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
      TransitiveMembers (effectiveHeaders headers overlay.heads) outer head)
    {result : Overlay V}
    (success : repairStages I registered headers [head] overlay proper = some result) :
    ∀ outer v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v →
      TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
  · cases collected : collectValidate (repairCollection I headers overlay proper head) with
    | none =>
      rw [repairStages_rejected I registered headers head [] overlay proper seeded collected] at success
      contradiction
    | some body =>
      rw [repairStages_collected I registered headers head [] overlay proper seeded body collected] at success
      have same : writeBody overlay head body = result := Option.some.inj success
      subst result
      intro outer v member
      exact repair_collect_members_mono_of_anchor I registered headers overlay proper head collected
        (fun outer key before included previous => anchors outer key before
          (repair_collected_natural I valid registered headers overlay proper head collected included) previous)
        outer v member
  · have same : overlay = result := Option.some.inj (by
      simpa only [repairStages, if_neg seeded] using success)
    subst result
    exact fun _ _ member => member

/-- Whole ACTUAL insertion-stage success derives the literal first suffix
step, its actual next overlay and continued tail. Every transitive family in
the computed prefix survives that first actual step. No singleton success,
natural-body certificate or desired next forest is an external premise. -/
theorem insertion_rehangStages_first_suffix_retains (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result ∧
      ∀ head rest, remaining = head :: rest →
        ∃ next, ∃ nextProper : ProperEffective current.jungle state.headers next,
          repairStages current registered state.headers [head] middle middleProper = some next ∧
          repairStages current registered state.headers rest next nextProper = some result ∧
          ∀ outer v, TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v →
            TransitiveMembers (effectiveHeaders state.headers next.heads) outer v := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
  have certificate := insertion_rehangStages_prefix_capture_anchor old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single reducible success
  dsimp only at certificate
  obtain ⟨middle, middleProper, executed, continued, anchors⟩ := certificate
  refine ⟨middle, middleProper, executed, continued, ?_⟩
  intro head rest order
  change remaining = head :: rest at order
  have headMember : head ∈ remaining := by rw [order]; exact List.mem_cons_self ..
  have headBound := insertionRepairSuffix_pre old.jungle current.jungle state.headers strict state.types old.vertices moved
    oldRegistered oldUnique source target adopted subtree head headMember
  have run : repairStages current registered state.headers ([head] ++ rest) middle middleProper = some result := by
    change repairStages current registered state.headers (head :: rest) middle middleProper = some result
    rw [← order]
    exact continued
  obtain ⟨next, nextProper, firstStep, tailRun⟩ := repairStages_split_success current registered state.headers
    [head] rest middle middleProper run
  refine ⟨next, nextProper, firstStep, tailRun, ?_⟩
  exact repair_step_members_mono_of_anchor current valid registered state.headers middle middleProper head
    (fun outer key before natural member => anchors head outer key headBound before member natural) firstStep

/-- The actual returned repair payload derives the same all-family
retention at its literal first suffix step, through real stage execution. -/
theorem insertion_rehangRepair_first_suffix_retains (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) (reducible : HUreducible (collapseGraph current) none) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents = some result) :
    let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let first := insertionRepairPrefix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let remaining := insertionRepairSuffix old.jungle current.jungle state.headers strict state.types old.vertices moved source
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
      repairStages current registered state.headers first initial proper = some middle ∧
      repairStages current registered state.headers remaining middle middleProper = some result.overlay ∧
      ∀ head rest, remaining = head :: rest →
        ∃ next, ∃ nextProper : ProperEffective current.jungle state.headers next,
          repairStages current registered state.headers [head] middle middleProper = some next ∧
          repairStages current registered state.headers rest next nextProper = some result.overlay ∧
          ∀ outer v, TransitiveMembers (effectiveHeaders state.headers middle.heads) outer v →
            TransitiveMembers (effectiveHeaders state.headers next.heads) outer v := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_rehangStages_first_suffix_retains old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single reducible executed

end LNF.Reducible
