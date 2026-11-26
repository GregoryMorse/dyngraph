module
public import MarkedTowerPlacementReturnGraphs

@[expose] public section

/-! Reassembly recovers the ACTUAL canonical deleted-header SCCs.
Neither the original partition nor the physical entries are assumed to
remain canonical: the acyclic parent quotient proves their recovery. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def markedTowerPlacementState (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) : MarkedStrongState.{u} where
  carrier := state.carrier
  vertices := state.vertices
  relation := markedTowerPlacementRelation state loopless q ret data
  header := state.header
  marks := state.marks
  strong := (marked_tower_placement_strong_and_quotient state loopless q ret data).1
  headerValid := marked_tower_placement_header_valid state loopless q ret data

theorem marked_tower_placement_deleted_path_projection (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (a b : state.carrier)
    (path : Reach (deleteVertex (markedTowerPlacementRelation state loopless q ret data) state.header) a b) :
    Reach (deleteVertex (markedLevelRelation state) (markedLevelLabel state state.header))
      (markedLevelLabel state a) (markedLevelLabel state b) := by
  apply reach_map_skipping (markedLevelLabel state) ?_ path
  intro x y edge
  by_cases same : markedLevelLabel state x = markedLevelLabel state y
  · exact Or.inl same
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · exact fun eq => edge.1 ((marked_level_root_fiber state x).mp eq)
    · exact fun eq => edge.2.1 ((marked_level_root_fiber state y).mp eq)
    · have quotient : quotientRelation (markedTowerPlacementRelation state loopless q ret data)
          (markedLevelLabel state) (markedLevelLabel state x) (markedLevelLabel state y) :=
        ⟨same, x, y, rfl, rfl, edge.2.2⟩
      rw [(marked_tower_placement_strong_and_quotient state loopless q ret data).2] at quotient
      exact quotient

theorem marked_tower_placement_deleted_scc_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (a b : state.carrier) :
    SameSCC (deleteVertex (markedTowerPlacementRelation state loopless q ret data) state.header) a b ↔
      markedLevelLabel state a = markedLevelLabel state b := by
  constructor
  · intro same
    exact acyclic_same_scc_eq (marked_level_flat state)
      ⟨marked_tower_placement_deleted_path_projection state loopless q ret data a b same.1,
        marked_tower_placement_deleted_path_projection state loopless q ret data b a same.2⟩
  · intro same
    by_cases root : markedLevelLabel state a = markedLevelLabel state state.header
    · have aEq := (marked_level_root_fiber state a).mp root
      have bEq := (marked_level_root_fiber state b).mp (same.symm.trans root)
      rw [aEq, bEq]
      exact sameSCC_refl _ _
    · have localPath : ∀ x y, markedLevelLabel state x = markedLevelLabel state a →
          markedLevelLabel state y = markedLevelLabel state a →
          Reach (deleteVertex (markedTowerPlacementRelation state loopless q ret data) state.header) x y := by
        intro x y hx hy
        have internal := single_entry_inflation_strong_fibers data.val x y (hx.trans hy.symm)
        apply reach_mono ?_ internal
        intro s t edge
        refine ⟨?_, ?_, edge.2.2⟩
        · intro eq
          exact root (hx.symm.trans (edge.1.symm.trans (congrArg (markedLevelLabel state) eq)))
        · intro eq
          exact root (hx.symm.trans (edge.2.1.symm.trans (congrArg (markedLevelLabel state) eq)))
      exact ⟨localPath a b rfl same.symm, localPath b a same.symm rfl⟩

theorem marked_tower_placement_actual_SCCs_recovered (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (t : state.carrier) :
    DeletedSCC (markedTowerPlacementRelation state loopless q ret data) state.header t =
      DeletedSCC state.relation state.header t := by
  funext a
  apply propext
  exact and_congr Iff.rfl ((marked_tower_placement_deleted_scc_iff state loopless q ret data t a).trans component_eq_iff)

theorem marked_tower_placement_entry_partition (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    StrongEntryPartition (markedTowerPlacementRelation state loopless q ret data)
      (markedLevelLabel state) (markedLevelEntry state) := by
  refine ⟨fun r => (marked_level_entry_spec state r).1, single_entry_inflation_strong_fibers data.val, ?_, ?_⟩
  · intro r
    rw [markedTowerPlacementRelation, single_entry_inflation_fiber_relation]
    exact data.val.internal_hu r
  · intro a b edge different
    exact single_entry_inflation_common_entry data.val a b different edge

/-- The recomputed canonical hierarchy entry is the same original
physical vertex, even though its quotient carrier is recomputed. -/
theorem marked_tower_placement_physical_entry_recovered (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (t : state.carrier) (different : t ≠ state.header) :
    markedLevelEntry (markedTowerPlacementState state loopless q ret data)
      (markedLevelLabel (markedTowerPlacementState state loopless q ret data) t) =
        markedLevelEntry state (markedLevelLabel state t) := by
  let assembled := markedTowerPlacementState state loopless q ret data
  have oldRegion := marked_level_child_fiber state t different
  have newRegion := marked_level_child_fiber assembled t different
  change (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) =
    DeletedSCC (markedTowerPlacementRelation state loopless q ret data) state.header t at newRegion
  rw [marked_tower_placement_actual_SCCs_recovered] at newRegion
  have regionEq : (fun a => markedLevelLabel assembled a = markedLevelLabel assembled t) =
      (fun a => markedLevelLabel state a = markedLevelLabel state t) := newRegion.trans oldRegion.symm
  have oldEntry := (marked_tower_placement_entry_partition state loopless q ret data).commonEntry
  have newEntry := (marked_level_entry_spec assembled (markedLevelLabel assembled t)).2.1
  have recoveredEntry : ∀ a b, ¬ (markedLevelLabel state a = markedLevelLabel state t) →
      markedLevelLabel state b = markedLevelLabel state t → assembled.relation a b →
      b = markedLevelEntry assembled (markedLevelLabel assembled t) := by
    intro a b outside inside edge
    exact newEntry a b (fun member => outside ((Iff.of_eq (congrFun regionEq a)).mp member))
      ((Iff.of_eq (congrFun regionEq b)).mpr inside) edge
  have newMember := (marked_level_entry_spec assembled (markedLevelLabel assembled t)).1
  have recoveredMember := (Iff.of_eq (congrFun regionEq
    (markedLevelEntry assembled (markedLevelLabel assembled t)))).mp newMember
  apply common_entry_unique (E := assembled.relation)
    (S := fun a : state.carrier => markedLevelLabel state a = markedLevelLabel state t) (fun member => different ((marked_level_root_fiber state t).mp member.symm))
    recoveredMember (assembled.strong _ _) recoveredEntry
  intro a b outside inside edge
  exact (oldEntry a b edge (fun same => outside (same.trans inside))).trans
    (congrArg (markedLevelEntry state) inside)

end ReducibleFlow.Formal

