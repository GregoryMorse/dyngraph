module
public import MarkedTowerPlacementHierarchy

@[expose] public section

/-! Independent exit choices preserve genuine singleton-clean hierarchy
positions and the WHOLE original core predicate in both directions. The
same physical marks/headers/regions are retained, not just their sizes. -/
namespace ReducibleFlow.Formal
universe u

theorem marked_tower_placement_inflatable_position_iff (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (a : state.carrier) :
    CanonicalInflatablePosition (markedTowerPlacementState state loopless q ret data) a ↔
      CanonicalInflatablePosition state a := by
  change (a ≠ state.header ∧ ¬ state.marks a ∧
    HierarchyDescent (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header (fun r => r = a) a) ↔ _
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (marked_tower_placement_hierarchy_iff state loopless q ret data (fun r => r = a) a).symm)

theorem marked_tower_placement_core_shape_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    CoreSelfcoreShape (markedTowerPlacementState state loopless q ret data) ↔ CoreSelfcoreShape state := by
  constructor
  · intro shape S e descent outside clean
    exact shape S e ((marked_tower_placement_hierarchy_iff state loopless q ret data S e).mp descent) outside clean
  · intro shape S e descent outside clean
    exact shape S e ((marked_tower_placement_hierarchy_iff state loopless q ret data S e).mpr descent) outside clean

/-- The entire original s-core acceptance predicate is independent of
which admissible current-level lift placement is chosen. -/
theorem marked_tower_placement_whole_core_predicate_iff (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    (markedTowerPlacementState state loopless q ret data).AllMarksValid ∧
      CoreSelfcoreShape (markedTowerPlacementState state loopless q ret data) ↔
        state.AllMarksValid ∧ CoreSelfcoreShape state :=
  and_congr (marked_tower_placement_joint_validity_iff state loopless q ret data)
    (marked_tower_placement_core_shape_iff state loopless q ret data)

end ReducibleFlow.Formal

