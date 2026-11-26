module
public import MarkedTowerPlacementRootValidity
public import HierarchyInsideRelationTransport
public import CanonicalInflatablePositions

@[expose] public section

/-! Complete physical hierarchy recovery in BOTH directions for decoded
placements. Immediate cells/entries are canonical, and deeper descents
see identical whole internal relations. No bounded-depth surrogate. -/
namespace ReducibleFlow.Formal
universe u

theorem marked_tower_placement_top_region (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (t : state.carrier) :
    ChildRegion (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header t =
      ChildRegion state.relation (fun _ => True) state.header t := by
  have first := child_region_global_scc (E := markedTowerPlacementRelation state loopless q ret data)
    (S := fun _ => True) (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  have second := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  exact first.trans ((marked_tower_placement_actual_SCCs_recovered state loopless q ret data t).trans second.symm)

theorem marked_tower_placement_top_descent_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (t e : state.carrier) (different : t ≠ state.header) :
    HierarchyDescent state.relation (fun _ => True) state.header (ChildRegion state.relation (fun _ => True) state.header t) e ↔
      HierarchyDescent (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header
        (ChildRegion state.relation (fun _ => True) state.header t) e := by
  let assembled := markedTowerPlacementState state loopless q ret data
  have oldHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have newHierarchy := (hierarchy_characterization assembled.vertices.elements assembled.vertices.complete (assembled.strong assembled.header)).mp assembled.headerValid
  have oldDifferent : markedLevelLabel state t ≠ markedLevelLabel state state.header :=
    fun same => different ((marked_level_root_fiber state t).mp same)
  have newDifferent : markedLevelLabel assembled t ≠ markedLevelLabel assembled assembled.header :=
    fun same => different ((marked_level_root_fiber assembled t).mp same)
  have oldCanonical := marked_level_child_original_descent state (markedLevelLabel state t) oldDifferent
  have newCanonical := marked_level_child_original_descent assembled (markedLevelLabel assembled t) newDifferent
  have oldRootRegion := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  have oldRegion := (marked_level_child_fiber state t different).trans oldRootRegion.symm
  rw [oldRegion] at oldCanonical
  have newRegion := marked_level_child_fiber assembled t different
  change (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) =
    DeletedSCC (markedTowerPlacementRelation state loopless q ret data) state.header t at newRegion
  rw [marked_tower_placement_actual_SCCs_recovered] at newRegion
  have fullRegion := newRegion.trans oldRootRegion.symm
  have entryEq : markedLevelEntry assembled (markedLevelLabel assembled t) = markedLevelEntry state (markedLevelLabel state t) :=
    marked_tower_placement_physical_entry_recovered state loopless q ret data t different
  rw [fullRegion, entryEq] at newCanonical
  constructor
  · intro descent
    have same := hierarchy_descent_header_unique oldHierarchy
      (fun v _ => by simpa only [inside_true_eq] using state.strong state.header v) descent oldCanonical
    exact same.symm ▸ newCanonical
  · intro descent
    have same := hierarchy_descent_header_unique newHierarchy
      (fun v _ => by simpa only [inside_true_eq] using assembled.strong assembled.header v) descent newCanonical
    exact same.symm ▸ oldCanonical

theorem marked_tower_placement_top_internal_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (t a b : state.carrier) (different : t ≠ state.header)
    (first : ChildRegion state.relation (fun _ => True) state.header t a)
    (second : ChildRegion state.relation (fun _ => True) state.header t b) :
    state.relation a b ↔ markedTowerPlacementRelation state loopless q ret data a b := by
  have region := child_region_global_scc (E := state.relation) (S := fun _ => True)
    (root := state.header) (t := t) (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
  rw [region] at first second
  have left := (deleted_class_iff_component different).mp first
  have right := (deleted_class_iff_component different).mp second
  exact (marked_tower_placement_internal_relation state loopless q ret data a b (left.symm.trans right)).symm

/-- Every original recursive node retains its complete physical region
and header, with no depth bound or region-membership assumption. -/
theorem marked_tower_placement_hierarchy_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (S : state.carrier → Prop) (e : state.carrier) :
    HierarchyDescent state.relation (fun _ => True) state.header S e ↔
      HierarchyDescent (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header S e := by
  let assembled := markedTowerPlacementState state loopless q ret data
  have oldHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have newHierarchy := (hierarchy_characterization assembled.vertices.elements assembled.vertices.complete (assembled.strong assembled.header)).mp assembled.headerValid
  constructor
  · intro descent
    exact hierarchy_global_descent_transfer oldHierarchy newHierarchy
      (fun v _ => by simpa only [inside_true_eq] using state.strong state.header v)
      (fun t different e => (marked_tower_placement_top_descent_iff state loopless q ret data t e different).mp)
      (fun t different a b => marked_tower_placement_top_internal_iff state loopless q ret data t a b different) descent
  · intro descent
    apply hierarchy_global_descent_transfer (V := state.carrier)
      (E := markedTowerPlacementRelation state loopless q ret data) (F := state.relation) (h := state.header)
      newHierarchy oldHierarchy
      (fun v _ => by simpa only [inside_true_eq] using
        (marked_tower_placement_strong_and_quotient state loopless q ret data).1 state.header v) ?_ ?_ descent
    · intro t different e immediate
      change HierarchyDescent (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header
        (ChildRegion (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header t) e at immediate
      rw [marked_tower_placement_top_region] at immediate
      rw [marked_tower_placement_top_region]
      exact (marked_tower_placement_top_descent_iff state loopless q ret data t e different).mpr immediate
    · intro t different a b first second
      change ChildRegion (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header t a at first
      change ChildRegion (markedTowerPlacementRelation state loopless q ret data) (fun _ => True) state.header t b at second
      rw [marked_tower_placement_top_region] at first second
      exact (marked_tower_placement_top_internal_iff state loopless q ret data t a b different first second).symm

end ReducibleFlow.Formal

