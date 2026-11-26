module
public import SelfcoreIndependentTowerRecovery
public import MarkedTowerPlacementCoreShape

@[expose] public section

/-! ALL independent matrices on the actual one-fat-child return frame are
literal admissible placements. Whole original core/hierarchy clauses follow
from the physical graph, retaining all return rows and other singleton cells. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def selfcoreActualTowerIndependentData (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state))
    (matrices : SelfcoreTowerExitMatrices (selfcoreActualTowerReturnFrame state loopless first second different ret)) :=
  selfcoreTowerReturnChoicesToInflationData state.vertices (fun r => (marked_level_entry_spec state r).1)
    (selfcoreTowerExitMatricesToReturnChoices (selfcoreActualTowerReturnFrame state loopless first second different ret) matrices)

public theorem independentOutgoing (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second) (ret : Option (MarkedLevelVertex state))
    (matrices : SelfcoreTowerExitMatrices (selfcoreActualTowerReturnFrame state loopless first second different ret))
    (a : state.carrier) (r : MarkedLevelVertex state) :
    (selfcoreActualTowerIndependentData state loopless first second different ret matrices).outgoing a r ↔
      selfcoreTowerDecodedExit (selfcoreActualTowerReturnFrame state loopless first second different ret) matrices
        (markedLevelLabel state a) ⟨a,rfl⟩ r :=
  selfcore_tower_matrix_choices_outgoing_cell_exact _ matrices (markedLevelLabel state a) ⟨a,rfl⟩ r

noncomputable def selfcoreActualTowerIndependentPlacement (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) (child : MarkedLevelVertex state)
    (singleton : ∀ q,q≠child → ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q)
    (matrices : SelfcoreTowerExitMatrices (selfcoreActualTowerReturnFrame state loopless first second different ret)) :
    MarkedTowerPlacementData state loopless child ret := by
  let frame := selfcoreActualTowerReturnFrame state loopless first second different ret
  let data := selfcoreActualTowerIndependentData state loopless first second different ret matrices
  let original := selfcoreTowerFixedSourcesToMatrices frame (selfcoreActualTowerFixedSources state loopless first second different ret)
  refine ⟨data,?_,?_,?_,?_⟩
  · funext a b
    apply propext
    change (∃ q,∃ atA : markedLevelLabel state a=q,∃ atB : markedLevelLabel state b=q,state.relation a b) ↔
      markedLevelLabel state a=markedLevelLabel state b ∧ state.relation a b
    exact ⟨fun ⟨q,atA,atB,edge⟩ => ⟨atA.trans atB.symm,edge⟩,
      fun ⟨same,edge⟩ => ⟨markedLevelLabel state a,rfl,same.symm,edge⟩⟩
  · intro a r other
    have matrixSame := selfcore_tower_singleton_matrix_unique frame (markedLevelLabel state a)
      (singleton (markedLevelLabel state a) other) (matrices (markedLevelLabel state a)) (original (markedLevelLabel state a))
    have decodedSame : selfcoreTowerDecodedExit frame matrices (markedLevelLabel state a) ⟨a,rfl⟩ r ↔
        selfcoreTowerDecodedExit frame original (markedLevelLabel state a) ⟨a,rfl⟩ r := by
      unfold selfcoreTowerDecodedExit
      rw [matrixSame]
    exact (independentOutgoing state loopless first second different ret matrices a r).trans
      (decodedSame.trans (selfcore_actual_tower_matrix_decodes_ALL_original_outgoing state loopless first second different ret
        (markedLevelLabel state a) ⟨a,rfl⟩ r))
  · intro a r returned
    have newReturned := (selfcoreTowerMatricesToFixedSources frame matrices).returned
      (markedLevelLabel state a) ⟨a,rfl⟩ r returned
    have oldReturned := (selfcoreActualTowerFixedSources state loopless first second different ret).returned
      (markedLevelLabel state a) ⟨a,rfl⟩ r returned
    exact (independentOutgoing state loopless first second different ret matrices a r).trans
      (newReturned.trans oldReturned.symm)
  · intro a
    have newEligible := selfcore_tower_matrix_choices_return_eligibility_derived frame matrices
      (markedLevelLabel state a) ⟨a,rfl⟩
    have oldEligible := (selfcoreActualTowerFixedSources state loopless first second different ret).eligible
      (markedLevelLabel state a) ⟨a,rfl⟩
    exact newEligible.trans oldEligible.symm

theorem selfcore_actual_tower_ALL_independent_matrices_original_hierarchy_recovered
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) (child : MarkedLevelVertex state)
    (singleton : ∀ q,q≠child → ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q)
    (matrices : SelfcoreTowerExitMatrices (selfcoreActualTowerReturnFrame state loopless first second different ret))
    (S : state.carrier → Prop) (e : state.carrier) :
    HierarchyDescent (singleEntryInflationRelation
      (selfcoreActualTowerIndependentData state loopless first second different ret matrices)) (fun _ => True) state.header S e ↔
      HierarchyDescent state.relation (fun _ => True) state.header S e :=
  (marked_tower_placement_hierarchy_iff state loopless child ret
    (selfcoreActualTowerIndependentPlacement state loopless first second different ret child singleton matrices) S e).symm

theorem selfcore_actual_tower_ALL_independent_matrices_whole_core_acceptance
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (first second : MarkedLevelVertex state) (different : first≠second)
    (ret : Option (MarkedLevelVertex state)) (child : MarkedLevelVertex state)
    (singleton : ∀ q,q≠child → ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q)
    (matrices : SelfcoreTowerExitMatrices (selfcoreActualTowerReturnFrame state loopless first second different ret)) :
    let assembled := markedTowerPlacementState state loopless child ret
      (selfcoreActualTowerIndependentPlacement state loopless first second different ret child singleton matrices)
    assembled.AllMarksValid ∧ CoreSelfcoreShape assembled ↔ state.AllMarksValid ∧ CoreSelfcoreShape state :=
  marked_tower_placement_whole_core_predicate_iff state loopless child ret
    (selfcoreActualTowerIndependentPlacement state loopless first second different ret child singleton matrices)

end ReducibleFlow.Formal

