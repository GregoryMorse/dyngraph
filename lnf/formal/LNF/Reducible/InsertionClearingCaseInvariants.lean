module

public import LNF.Reducible.InsertionClearingEntryCases

public section

/-!
Complete ACTUAL adopting-insertion maintained invariants without current HU
for computed-unheaded clearing, primitive old-root targets and primitive
old source ancestry. First-repair entries and global back coverage are
derived internally, not supplied as whole-run boundary certificates.
Both actual forest phases, real commit headers/types and both exact counters
are covered. Other headed-target cases, preceding driver/physical refinement
and costs remain open; no paper-level completion is asserted.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- If the ACTUAL computed clearing leaves target unheaded, whole adopting
success DERIVES current HU and FULL committed MaintainedInvariant, including
every family/header/type and both counters. Initial full entries and the
ENTIRE actual first-repair boundary are derived internally; no current HU,
oracle, output map, source-loop case or repair certificate is assumed. -/
theorem adoptingInsertionForestStages_unheaded_clearing_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (unheaded :
      let strict := maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      effectiveHeaders state.headers initial.heads target = none)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have initialExcept := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique state oldInvariant.1
    moved region parents source target single
  dsimp only at initialExcept unheaded
  have initialFull := nonbackEntries_of_erased_target_none current (effectiveHeaders state.headers initial.heads)
    source target unheaded initialExcept
  apply adoptingInsertionForestStages_entry_certified_invariant old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved source target adopted subtree parents single _ success
  intro repaired repairRun
  have full := (rehangRepair_full_entry_members_from_clearing old current valid oldRegistered oldUnique registered state
    oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents initialFull repairRun).1
  intro outer a b edge nonback different member
  exact full outer a b (erased_edge_current current source target a b edge) nonback different member

/-- A primitive OLD real-root target supplies computed target NONE from
old R1 and the literal clear/lift pass. Actual whole success then derives
current HU and the COMPLETE committed invariant in ALL source-loop cases.
No unheaded current/output map or entry/back certificate is supplied. -/
theorem adoptingInsertionForestStages_old_root_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (oldRoot : old.jungle.parent target = none)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  have unheaded := insertion_clearing_target_none_of_old_root old current oldRegistered oldUnique state oldInvariant.1
    moved target oldRoot
  exact adoptingInsertionForestStages_unheaded_clearing_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved source target adopted subtree parents single unheaded success

/-- Primitive OLD source ancestry, rather than assumed current HU, derives
the ACTUAL clearing's full updated-pair entry boundary. It survives every
actual repair stage and both forest phases. Actual whole success gives
current HU and FULL committed R1/R2/R3 with exact counters in ALL cases.
The OLD source-ancestor condition is an explicit TREE subclass. -/
theorem adoptingInsertionForestStages_old_source_ancestor_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (oldBelow : old.jungle.Anc source target)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  have initialFull := insertion_clearing_nonback_entries_of_old_source_ancestor old current oldValid oldRegistered oldUnique
    state oldInvariant.1 moved source target adopted subtree parents single oldBelow
  apply adoptingInsertionForestStages_entry_certified_invariant old current oldValid valid oldRegistered oldUnique registered
    sameRegistry state oldInvariant moved source target adopted subtree parents single _ success
  intro repaired repairRun
  have full := (rehangRepair_full_entry_members_from_clearing old current valid oldRegistered oldUnique registered state
    oldInvariant.1 moved (Or.inr ⟨target, subtree⟩) parents initialFull repairRun).1
  intro outer a b edge nonback different member
  exact full outer a b (erased_edge_current current source target a b edge) nonback different member

/-- The two proved ACTUAL clearing cases yield complete adopting insertion
semantics: computed target NONE OR OLD source-to-target ancestry. Old-root
targets are derived members of the first case. No current HU, wanted output
or whole-repair boundary is supplied. The complementary headed-target,
old-nonancestor case remains open; this is not a general completion claim. -/
theorem adoptingInsertionForestStages_clearing_cases_invariant (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (clearingCase :
      (let strict := maintained_strict_headers old oldRegistered oldUnique state oldInvariant.1
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      effectiveHeaders state.headers initial.heads target = none) ∨ old.jungle.Anc source target)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state oldInvariant.1 moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    HUreducible (collapseGraph current) none ∧
      MaintainedInvariant current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state) := by
  rcases clearingCase with unheaded | oldBelow
  · exact adoptingInsertionForestStages_unheaded_clearing_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved source target adopted subtree parents single unheaded success
  · exact adoptingInsertionForestStages_old_source_ancestor_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved source target adopted subtree parents single oldBelow success

end LNF.Reducible
