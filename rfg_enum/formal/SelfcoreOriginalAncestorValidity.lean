module
public import SelfcoreOriginalAncestorChainLevels

@[expose] public section

/-! Marked validity on ALL proper canonical frame nodes derives from the
original conjunction and actual rooted marked child transports. -/
namespace ReducibleFlow.Formal
open Classical

public theorem portPrivate_SelfcoreOriginalAncestorValidity_nodeRegionExt (state : MarkedStrongState.{0})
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
variable (state : MarkedStrongState.{0}) (valid : state.AllMarksValid)
    (m : state.carrier) (marked : state.marks m)
    (terminal : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
    (finalRegion : frame.region depth=terminal.region)

include finalRegion in
public theorem terminalInside (i : Nat) (bounded : i≤depth) (a : state.carrier) (inside : terminal.region a) : frame.region i a :=
  tower_ancestor_frame_nested state frame i depth bounded (by omega) a (finalRegion.symm ▸ inside)

include marked least finalRegion valid in
public theorem topValid (positive : 0<depth) :
    ((selfcoreOriginalAncestorNode state frame 1 (by omega) (by omega)).returnState state).AllMarksValid := by
  have markFirst := terminalInside state terminal frame finalRegion 1 (by omega) m least.2.1
  have first : ChildRegion state.relation (fun _ => True) state.header (frame.representative 0)=frame.region 1 := by
    simpa only [frame.initial,frame.initialHeader] using (frame.nextRegion 0 (by omega)).symm
  have shared := (Iff.of_eq (congrFun first m)).mpr markFirst
  have different : m≠state.header := shared.2.1
  have self : ChildRegion state.relation (fun _ => True) state.header m m :=
    ⟨trivial,different,sameSCC_refl _ _⟩
  have physical : DeletedSCC state.relation state.header m=frame.region 1 := by
    have entire := child_region_global_scc (E := state.relation) (S := fun _ => True) (root := state.header) (t := m)
      (fun _ _ outside _ _ => False.elim (outside trivial)) trivial
    exact entire.symm.trans ((overlapping_children_eq self shared).trans first)
  let q := markedLevelLabel state m
  have proper : q≠markedLevelLabel state state.header :=
    fun same => different ((marked_level_root_fiber state m).mp same)
  let top := originalTowerLevelChildNode state q proper
  have region : top.region=frame.region 1 :=
    (marked_level_child_fiber state m different).trans physical
  obtain ⟨a,inside,notMark⟩ := least.2.2.1
  have aIn := terminalInside state terminal frame finalRegion 1 (by omega) a inside
  have fat : MarkedLevelFatChild state q := by
    refine ⟨⟨a,m,?_,rfl,notMark⟩,m,marked,rfl⟩
    exact (Iff.of_eq (congrFun region a)).mpr aIn
  have native := ((marked_level_joint_conjunction state).mp valid).2 q proper fat
  have actual : (top.returnState state).AllMarksValid := by
    rw [original_tower_level_child_state_exact]
    exact native
  have equal := portPrivate_SelfcoreOriginalAncestorValidity_nodeRegionExt state top (selfcoreOriginalAncestorNode state frame 1 (by omega) (by omega)) region
  exact equal ▸ actual

include valid marked least finalRegion in
theorem selfcore_original_ancestor_ALL_actual_marked_validity
    (i : Nat) (positive : 0<i) (bounded : i≤depth) :
    ((selfcoreOriginalAncestorNode state frame i positive bounded).returnState state).AllMarksValid := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases first : i=0
    · subst i
      exact topValid state valid m marked terminal least frame finalRegion (by omega)
    · have previousPositive : 0<i := by omega
      have before : i<depth := by omega
      let parent := selfcoreOriginalAncestorNode state frame i previousPositive (by omega)
      let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i previousPositive before
      have proper := selfcore_original_ancestor_selected_child_proper state m terminal least frame finalRegion i previousPositive before
      have fat := selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i previousPositive before
      have parentValid := ih previousPositive (by omega)
      have native := ((marked_level_joint_conjunction (parent.returnState state)).mp parentValid).2 q proper fat
      obtain ⟨next,region,iso,root,marks⟩ := original_tower_node_step_binding state parent q proper fat
      have nextValid := (marked_state_joint_validity_relabel _ _ iso marks).mp native
      have childRegion := selfcore_original_ancestor_selected_child_ENTIRE_next_region state m terminal least frame finalRegion i previousPositive before
      have equal := portPrivate_SelfcoreOriginalAncestorValidity_nodeRegionExt state next (selfcoreOriginalAncestorNode state frame (i+1) positive bounded) (region.trans childRegion)
      exact equal ▸ nextValid

include valid marked least finalRegion in
theorem selfcore_original_terminal_actual_marked_validity : (terminal.returnState state).AllMarksValid := by
  have positive : 0<depth := by
    by_cases yes : 0<depth
    · exact yes
    · have zero : depth=0 := by omega
      have whole : terminal.region=(fun _ => True) := finalRegion.symm.trans (zero ▸ frame.initial)
      exact False.elim (terminal.outsideHeader (by rw [whole]; trivial))
  have actual := selfcore_original_ancestor_ALL_actual_marked_validity state valid m marked terminal least frame finalRegion depth positive (by omega)
  have equal := portPrivate_SelfcoreOriginalAncestorValidity_nodeRegionExt state (selfcoreOriginalAncestorNode state frame depth positive (by omega)) terminal finalRegion
  exact equal ▸ actual

noncomputable def selfcoreOriginalAncestorLiteralMLevel (i : Nat) (positive : 0<i) (before : i<depth) : SelfcoreLiteralMLevel :=
  selfcoreOriginalNodeMSourceLiteralLevel state
    (selfcoreOriginalAncestorNode state frame i positive (by omega))
    (selfcore_original_ancestor_ALL_actual_marked_validity state valid m marked terminal least frame finalRegion i positive (by omega))
    (selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before)
    (selfcore_original_ancestor_selected_child_proper state m terminal least frame finalRegion i positive before)
    (selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i positive before)

@[implicit_reducible] noncomputable def selfcoreOriginalAncestorNativeMLevels : List SelfcoreLiteralMLevel :=
  ((finListing (depth-1)).elements.map (fun j => selfcoreOriginalAncestorLiteralMLevel
    state valid m marked terminal least frame finalRegion (j.val+1) (by omega) (by have bound := j.isLt; omega))).reverse

theorem selfcore_original_ancestor_NATIVE_M_list_exact_WHOLE_length :
    (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion).length=depth-1 := by
  simp only [selfcoreOriginalAncestorNativeMLevels,List.length_reverse,List.length_map,fin_listing_length]

theorem selfcore_original_ancestor_NATIVE_M_list_ALL_original_levels
    (i : Nat) (positive : 0<i) (before : i<depth) :
    selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion i positive before ∈
      selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion := by
  apply List.mem_reverse.mpr
  apply List.mem_map.mpr
  let index : Fin (depth-1) := ⟨i-1,by omega⟩
  refine ⟨index,(finListing (depth-1)).complete index,?_⟩
  have same : index.val+1=i := by change i-1+1=i; omega
  simp only [same]

theorem selfcore_original_ancestor_NATIVE_M_ALL_source_keys (i : Nat) (positive : 0<i) (before : i<depth) :
    flatMarkedPhysicalMSourceKey
      (markedLevelVertices ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state))
      (markedLevelRelation ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state))
      (selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before)
      (markedLevelLabel ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state) none)=
    selfcoreLiteralMLevelKey (selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion i positive before) :=
  selfcore_original_node_source_literal_M_level_FULL_physical_key_exact state
    (selfcoreOriginalAncestorNode state frame i positive (by omega))
    (selfcore_original_ancestor_ALL_actual_marked_validity state valid m marked terminal least frame finalRegion i positive (by omega))
    (selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before)
    (selfcore_original_ancestor_selected_child_proper state m terminal least frame finalRegion i positive before)
    (selfcore_original_ancestor_selected_child_actual_fat state m marked terminal least frame finalRegion i positive before)

theorem selfcore_original_ancestor_NATIVE_M_list_ALL_exact_source_order
    (j : Nat) (bounded : j<depth-1) :
    (selfcoreOriginalAncestorNativeMLevels state valid m marked terminal least frame finalRegion)[j]'(by
      simpa only [selfcoreOriginalAncestorNativeMLevels,List.length_reverse,List.length_map,fin_listing_length] using bounded)=
    selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion
      (depth-1-j) (by omega) (by omega) := by
  unfold selfcoreOriginalAncestorNativeMLevels
  rw [List.getElem_reverse,List.getElem_map]
  simp only [List.length_map,finListing,List.getElem_finRange,Fin.val_cast,List.length_finRange]
  have position : depth-1-1-j+1=depth-1-j := by omega
  exact congrArg (fun p : {k : Nat // 0<k ∧ k<depth} =>
    selfcoreOriginalAncestorLiteralMLevel state valid m marked terminal least frame finalRegion p.val p.property.1 p.property.2)
    (Subtype.ext (a1 := (⟨depth-1-1-j+1,by omega,by omega⟩ : {k : Nat // 0<k ∧ k<depth}))
      (a2 := ⟨depth-1-j,by omega,by omega⟩) position)

end
end ReducibleFlow.Formal

