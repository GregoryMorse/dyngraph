module
public import SelfcoreOriginalCanonicalCodeRecovery

@[expose] public section

/-! Actual outer A role is the original mark's full SCC. Its child is the
first physical canonical region, and every other cell is a singleton. -/
namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreOriginalOuterAShape_nodeRegionExt (state : MarkedStrongState.{0})
    (first second : OriginalTowerReturnNode state) (same : first.region=second.region) : first=second := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun v _ => by simpa only [inside_true_eq] using state.strong state.header v
  rcases first with ⟨region,entry,descent,outside⟩
  rcases second with ⟨other,otherEntry,otherDescent,otherOutside⟩
  change region=other at same
  cases same
  have values := hierarchy_descent_header_unique hierarchy flow descent otherDescent
  have entries : entry=otherEntry := Subtype.ext values
  cases entries
  rfl

section
variable (state : MarkedStrongState.{0}) (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (terminal : OriginalTowerReturnNode state)
  (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
  {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
  (finalRegion : frame.region depth=terminal.region)

include least in
public theorem markDifferent : m≠state.header := by
  intro same
  exact terminal.outsideHeader (same ▸ least.2.1)

include finalRegion in
public theorem positiveDepth : 0<depth :=
  selfcore_original_terminal_complete_frame_depth_positive state terminal frame finalRegion

include least finalRegion in
public theorem insideFirst : frame.region 1 m :=
  tower_ancestor_frame_nested state frame 1 depth (by have h := positiveDepth state terminal frame finalRegion; omega)
    (by omega) m (finalRegion.symm ▸ least.2.1)

include least finalRegion in
theorem selfcore_original_outer_A_FULL_child_region_exact :
    (fun a => markedLevelLabel state a=markedLevelLabel state m)=frame.region 1 := by
  have different := markDifferent state m terminal least
  have first := frame.nextRegion 0 (positiveDepth state terminal frame finalRegion)
  rw [frame.initial,frame.initialHeader] at first
  have shared : ChildRegion state.relation (fun _ => True) state.header (frame.representative 0) m :=
    first ▸ insideFirst state m terminal least frame finalRegion
  have self : ChildRegion state.relation (fun _ => True) state.header m m :=
    ⟨trivial,different,sameSCC_refl _ _⟩
  have common := overlapping_children_eq self shared
  have fiber := marked_level_child_fiber state m different
  have own : DeletedSCC state.relation state.header m=ChildRegion state.relation (fun _ => True) state.header m := by
    funext a
    simp only [ChildRegion,inside_true_eq,true_and]
  exact fiber.trans (own.trans (common.trans first.symm))

include least in
theorem selfcore_original_outer_A_marked_child_proper :
    markedLevelLabel state m≠markedLevelLabel state state.header := by
  intro same
  exact markDifferent state m terminal least ((marked_level_root_fiber state m).mp same)

include least finalRegion marked in
theorem selfcore_original_outer_A_actual_marked_fat_child :
    MarkedLevelFatChild state (markedLevelLabel state m) := by
  obtain ⟨a,inside,different⟩ := least.2.2.1
  have first := tower_ancestor_frame_nested state frame 1 depth
    (by have h := positiveDepth state terminal frame finalRegion; omega) (by omega) a (finalRegion.symm ▸ inside)
  have fiber := selfcore_original_outer_A_FULL_child_region_exact state m terminal least frame finalRegion
  have member : markedLevelLabel state a=markedLevelLabel state m := Eq.mpr (congrFun fiber a) first
  exact ⟨⟨m,a,rfl,member,Ne.symm different⟩,m,marked,rfl⟩

include shape marks least finalRegion marked in
theorem selfcore_original_outer_A_ALL_other_cells_singleton :
    ∀ q,q≠markedLevelLabel state m → ∀ a,markedLevelLabel state a=q → a=markedLevelEntry state q :=
  selfcore_actual_single_mark_core_path_ALL_other_cells_singleton state shape m marks
    (.root : MarkedFatReturnPath state state) (markedLevelLabel state m)
    (selfcore_original_outer_A_marked_child_proper state m terminal least)
    (selfcore_original_outer_A_actual_marked_fat_child state m marked terminal least frame finalRegion)

include least finalRegion in
theorem selfcore_original_outer_A_FIRST_actual_node_is_original_child :
    selfcoreOriginalAncestorNode state frame 1 (by omega)
      (by have h := positiveDepth state terminal frame finalRegion; omega)=
    originalTowerLevelChildNode state (markedLevelLabel state m)
      (selfcore_original_outer_A_marked_child_proper state m terminal least) :=
  portPrivate_SelfcoreOriginalOuterAShape_nodeRegionExt state _ _ (selfcore_original_outer_A_FULL_child_region_exact state m terminal least frame finalRegion).symm

noncomputable def selfcoreOriginalOuterAPhysicalPrimitive :
    FlatMarkedWholeValidGraph (MarkedLevelVertex state) (markedLevelLabel state state.header) (markedLevelLabel state m) :=
  ⟨⟨markedLevelRelation state,marked_level_strong _,marked_level_flat _,marked_level_relation_loopless _⟩,
    ((marked_level_joint_conjunction state).mp valid).1 _ ⟨m,marked,rfl⟩⟩

end
end ReducibleFlow.Formal

