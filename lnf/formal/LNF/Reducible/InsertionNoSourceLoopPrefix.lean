module

public import LNF.Reducible.InsertionNoSourceLoopReturns
import LNF.Reducible.ClearFamilies

public section

/-!
Actual clearing and prefix completeness in the no-source-loop insertion case.
Source is proved outside the computed affected set, not supplied as an
unaffected-family premise. The literal whole repair supplies both executions.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Source is absent from the ACTUAL affected set when target has no
natural return to source. An affected-chain occurrence would be an OLD
source-family member in the moved subtree; old natural returns survive the
adoption, contradicting the no-source-loop case. No HU premise is needed. -/
theorem insertion_no_source_loop_source_unaffected (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) :
    source ∉ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  have sourceOutside : source ∉ moved := by
    intro included
    have reverse := ((ancestor_iff_interval current.jungle target source).mp ((subtree source).mp included)).1
    have forward := current.jungle.parent_strict target
    rw [adopted] at forward
    omega
  intro included
  obtain ⟨origin, movedOrigin, selected⟩ := (affectedSet_mem old.jungle current.jungle state.headers strict
    state.types old.vertices moved oldRegistered source).mp included
  rcases selected with ⟨_, same⟩ | visited
  · exact sourceOutside (same ▸ movedOrigin)
  · cases link : state.headers origin with
    | none =>
      rw [link, affectedChain_none] at visited
      contradiction
    | some first =>
      rw [link] at visited
      have before := affectedChain_members old.jungle current.jungle state.headers strict origin first source visited
      have order := header_reach_pre old.jungle state.headers (fun p v edge => strict v p edge) before
      have smaller := strict origin first link
      have different : source ≠ origin := by
        intro same
        rw [same] at order
        omega
      have oldMember : TransitiveMembers state.headers source origin :=
        (header_members_iff_transitive old.jungle state.headers (fun p v edge => strict v p edge)
          source origin).mp ⟨different, Reach.tail before link⟩
      have evidence := forest
      obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
      have oldNatural : NaturalMembers old source origin := by
        rw [oldHeaders] at oldMember
        exact collapse_members_return old oldValid oldRegistered oldUnique oldRun oldMember
      have currentNatural := insertion_source_old_natural_preserved old current moved source target
        adopted subtree parents single oldNatural
      exact (insertion_no_source_loop_return_outside current valid moved source target adopted subtree
        noSourceLoop currentNatural.2.2) movedOrigin

/-- Source's computed CLEARING family is already its ENTIRE current
natural family in the no-source-loop case. Both its unaffected status and
the old/current natural-family equivalence are derived from primitives. -/
theorem insertion_no_source_loop_clearing_source_exact (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    ∀ v, TransitiveMembers (effectiveHeaders state.headers initial.heads) source v ↔ NaturalMembers current source v := by
  dsimp only
  have unaffected := insertion_no_source_loop_source_unaffected old current oldValid valid oldRegistered oldUnique
    state forest moved source target adopted subtree parents single noSourceLoop
  have evidence := forest
  obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
  intro v
  have oldExact : TransitiveMembers state.headers source v ↔ NaturalMembers old source v := by
    rw [oldHeaders]
    exact collapse_members_iff_natural old oldValid oldRegistered oldUnique oldRun source v
  have currentOld := insertion_no_source_loop_natural_iff old current valid moved source target
    adopted subtree parents single noSourceLoop v
  have cleared := maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle
    moved (Or.inr ⟨target, subtree⟩) parents source v
  constructor
  · intro member
    exact currentOld.mpr (oldExact.mp (cleared.mp member).2)
  · intro natural
    exact cleared.mpr ⟨unaffected, oldExact.mpr (currentOld.mp natural)⟩

/-- An ACTUAL successful whole rehangStages run in the no-source-loop
case derives its literal prefix and suffix runs, a complete source family,
all complete later families, the unchanged-pair entry boundary, and the
global natural upper bound. No current oracle or desired middle map is input. -/
theorem insertion_no_source_loop_rehangStages_prefix_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {result : Overlay V}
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
      (∀ v, TransitiveMembers (effectiveHeaders state.headers middle.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers middle.heads) source ∧
      NonbackEntriesExcept current (effectiveHeaders state.headers middle.heads) source target ∧
      (∀ head v, TransitiveMembers (effectiveHeaders state.headers middle.heads) head v → NaturalMembers current head v) := by
  dsimp only
  have certificate := insertion_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only [InsertionPrefixCertificate] at certificate
  obtain ⟨middle, middleProper, executed, continued, entries, _, _, later, upper, _⟩ := certificate
  have framed := insertion_rehangStages_prefix_earlier_frame old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  dsimp only at framed
  obtain ⟨other, otherProper, otherExecuted, _, _, frame⟩ := framed
  have same : other = middle := Option.some.inj (otherExecuted.symm.trans executed)
  subst other
  have initialExact := insertion_no_source_loop_clearing_source_exact old current oldValid valid oldRegistered oldUnique
    state forest moved source target adopted subtree parents single noSourceLoop
  dsimp only at initialExact
  refine ⟨middle, middleProper, executed, continued, ?_, later, entries, upper⟩
  intro v
  exact (frame source v (Nat.le_refl _)).symm.trans (initialExact v)

/-- The ACTUAL returned rehangRepair payload derives the complete
source/later-family prefix certificate through its literal stage execution.
Only the whole repair result is supplied; neither component run is input. -/
theorem insertion_no_source_loop_rehangRepair_prefix_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {result : RepairResult V}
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
      (∀ v, TransitiveMembers (effectiveHeaders state.headers middle.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers middle.heads) source ∧
      NonbackEntriesExcept current (effectiveHeaders state.headers middle.heads) source target ∧
      (∀ head v, TransitiveMembers (effectiveHeaders state.headers middle.heads) head v → NaturalMembers current head v) := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  exact insertion_no_source_loop_rehangStages_prefix_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single noSourceLoop executed

end LNF.Reducible
