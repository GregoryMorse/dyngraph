module

import LNF.Reducible.InsertionEnclosingFamilyFrame
public import LNF.Reducible.InsertionNoSourceLoopSourceFrame
import LNF.Reducible.InsertionCommittedForest
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
Full source and later-family completeness after BOTH actual insertion
forest phases and their actual ordered commit in the no-source-loop case.
The actual repair target read and current return links derive the enclosing
header's strict position before source. No current HU/oracle is needed
for any successful action; primitive HU derives actual accepted execution.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The ACTUAL successful composed two-phase forest action has the
ENTIRE source family and EVERY later family CURRENT-natural and complete.
First repair completeness is retained through literal enclosing execution:
the actual target-read header is strictly before source, as equality would
give the forbidden current source-to-target family return. No current HU,
desired final map or separately supplied component execution is required. -/
theorem insertion_no_source_loop_adopting_source_later_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) :
    (∀ v, TransitiveMembers (effectiveHeaders state.headers final.overlay.heads) source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (effectiveHeaders state.headers final.overlay.heads) source := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents source target success
  have families := insertion_no_source_loop_rehangRepair_source_later_complete old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single noSourceLoop repairRun
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents (single_insertion_edge_superset old current source target single) repairRun
  have targetEntry := insertion_rehangRepair_target_entry_of_success old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single repairRun
  have earlier : ∀ head, effectiveHeaders state.headers repaired.overlay.heads target = some head →
      current.jungle.pre (some head) < current.jungle.pre (some source) := by
    intro head read
    rcases targetEntry head read with same | natural
    · subst head
      exact False.elim (noSourceLoop (returned target source read))
    · exact proper_ancestor_pre_lt natural.2.1 (Ne.symm natural.1)
  rw [same]
  refine ⟨?_, ?_⟩
  · intro v
    have frame := insertionEnclosingStages_later_family_frame current registered state.headers repaired.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents repairRun) source target source earlier enclosingRun v
    exact frame.symm.trans (families.1 v)
  · intro inner v later
    have frame := insertionEnclosingStages_later_family_frame current registered state.headers repaired.overlay
      (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents repairRun) source target inner
      (fun head read => Nat.lt_trans (earlier head read) later) enclosingRun v
    exact frame.symm.trans (families.2 inner v later)

/-- The ACTUAL ordered commit after both successful forest phases
retains complete CURRENT-natural source and later families. The entire
committed header realization is derived from the actual whole action,
without a supplied map/log contract or a current HU premise. -/
theorem insertion_no_source_loop_committed_source_later_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final)
    (selfEdge : V → Bool) :
    (∀ v, TransitiveMembers (commitOverlay final.overlay final.demotions selfEdge state).headers source v ↔ NaturalMembers current source v) ∧
      LaterFamiliesExact current (commitOverlay final.overlay final.demotions selfEdge state).headers source := by
  rw [adoptingInsertionForestStages_commit_headers old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents source target success selfEdge]
  exact insertion_no_source_loop_adopting_source_later_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single noSourceLoop success

/-- Primitive HU DERIVES a real accepted two-phase forest action whose
ACTUAL committed source and EVERY later family are exactly CURRENT-natural
in the no-source-loop case. Accepted execution and exact families are
outputs. Earlier/enclosing-family lower bounds and full invariants remain. -/
theorem insertion_no_source_loop_hu_committed_source_later_complete (old current : CollapseInputs V) (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (noSourceLoop : ¬ NaturalMembers current source target)
    (hu : HUreducible (collapseGraph current) none) :
    ∃ final, adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents source target = some final ∧
      (∀ v, TransitiveMembers (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers source v ↔
        NaturalMembers current source v) ∧
      LaterFamiliesExact current (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).headers source := by
  obtain ⟨final, executed, _, _⟩ := adoptingInsertionForestStages_hu_accepts old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single hu
  have families := insertion_no_source_loop_committed_source_later_complete old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single noSourceLoop executed (fun h => current.edge h h)
  exact ⟨final, executed, families.1, families.2⟩

end LNF.Reducible
