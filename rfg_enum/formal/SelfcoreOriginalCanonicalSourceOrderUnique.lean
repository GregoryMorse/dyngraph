module
public import SelfcoreOriginalAncestorValidity
public import SelfcoreChainAncestryUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

/-- The region determines the physical entry and all return-state fields. -/
theorem selfcore_original_source_node_region_unique (state : MarkedStrongState.{0})
    (first second : OriginalTowerReturnNode state) (same : first.region=second.region) : first=second := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun v _ => by simpa only [inside_true_eq] using state.strong state.header v
  rcases first with ⟨region,entry,descent,outside⟩
  rcases second with ⟨other,otherEntry,otherDescent,otherOutside⟩
  change region=other at same
  cases same
  have entries : entry=otherEntry := Subtype.ext
    (hierarchy_descent_header_unique hierarchy flow descent otherDescent)
  cases entries
  rfl

theorem selfcore_original_source_marked_literal_level_node_congruence
    (state : MarkedStrongState.{0}) (first second : OriginalTowerReturnNode state)
    (same : first=second) (m : state.carrier)
    (memberFirst : first.region m) (memberSecond : second.region m)
    (validFirst : (first.returnState state).AllMarksValid)
    (validSecond : (second.returnState state).AllMarksValid)
    (differentFirst : markedLevelLabel (first.returnState state) (some ⟨m,memberFirst⟩)≠
      markedLevelLabel (first.returnState state) (first.returnState state).header)
    (differentSecond : markedLevelLabel (second.returnState state) (some ⟨m,memberSecond⟩)≠
      markedLevelLabel (second.returnState state) (second.returnState state).header)
    (fatFirst : MarkedLevelFatChild (first.returnState state)
      (markedLevelLabel (first.returnState state) (some ⟨m,memberFirst⟩)))
    (fatSecond : MarkedLevelFatChild (second.returnState state)
      (markedLevelLabel (second.returnState state) (some ⟨m,memberSecond⟩))) :
    selfcoreOriginalNodeMSourceLiteralLevel state first validFirst
      (markedLevelLabel (first.returnState state) (some ⟨m,memberFirst⟩)) differentFirst fatFirst=
    selfcoreOriginalNodeMSourceLiteralLevel state second validSecond
      (markedLevelLabel (second.returnState state) (some ⟨m,memberSecond⟩)) differentSecond fatSecond := by
  cases same
  rfl

section
variable (state : MarkedStrongState.{0}) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (firstTerminal secondTerminal : OriginalTowerReturnNode state)
  (firstLeast : OriginalLeastFatMarkNode state m firstTerminal.region firstTerminal.entry.val)
  (secondLeast : OriginalLeastFatMarkNode state m secondTerminal.region secondTerminal.entry.val)
  {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth)
  (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region)
  (secondEnd : second.region secondDepth=secondTerminal.region)

include firstLeast secondLeast in
theorem selfcore_original_least_terminal_source_node_unique : firstTerminal=secondTerminal := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have flow : FlowOn state.relation (fun _ => True) state.header :=
    fun v _ => by simpa only [inside_true_eq] using state.strong state.header v
  have regions := hierarchy_least_fat_mark_node_unique hierarchy flow m firstLeast.1 secondLeast.1
    firstLeast.2.1 secondLeast.2.1 firstLeast.2.2.1 secondLeast.2.2.1 firstLeast.2.2.2 secondLeast.2.2.2
  exact selfcore_original_source_node_region_unique state firstTerminal secondTerminal regions.1

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_least_terminal_source_depth_unique : firstDepth=secondDepth := by
  have nodes := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  exact tower_ancestor_same_terminal_depth state first second
    (firstEnd.trans ((congrArg OriginalTowerReturnNode.region nodes).trans secondEnd.symm))

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_ALL_canonical_source_nodes_unique
    (i : Nat) (positive : 0<i) (firstBound : i≤firstDepth) (secondBound : i≤secondDepth) :
    selfcoreOriginalAncestorNode state first i positive firstBound=
      selfcoreOriginalAncestorNode state second i positive secondBound := by
  have nodes := selfcore_original_least_terminal_source_node_unique state m firstTerminal secondTerminal firstLeast secondLeast
  have regions := (tower_ancestor_same_terminal_prefix state first second
    (firstEnd.trans ((congrArg OriginalTowerReturnNode.region nodes).trans secondEnd.symm)) i firstBound secondBound).1
  exact selfcore_original_source_node_region_unique state _ _ regions

/- Equality includes the actual filtered physical listing, fresh return, entry,
marks, and the LAST-occurrence quotient listing; no order premise is supplied. -/
include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_ALL_canonical_source_ordered_return_snapshot_unique
    (i : Nat) (positive : 0<i) (firstBound : i≤firstDepth) (secondBound : i≤secondDepth) :
    (⟨(selfcoreOriginalAncestorNode state first i positive firstBound).returnState state,
      markedLevelVertices ((selfcoreOriginalAncestorNode state first i positive firstBound).returnState state)⟩ :
      (s : MarkedStrongState.{0}) × FiniteListing (MarkedLevelVertex s))=
    ⟨(selfcoreOriginalAncestorNode state second i positive secondBound).returnState state,
      markedLevelVertices ((selfcoreOriginalAncestorNode state second i positive secondBound).returnState state)⟩ := by
  have nodes := selfcore_original_ALL_canonical_source_nodes_unique state m firstTerminal secondTerminal
    firstLeast secondLeast first second firstEnd secondEnd i positive firstBound secondBound
  exact congrArg (fun node : OriginalTowerReturnNode state =>
    (⟨node.returnState state,markedLevelVertices (node.returnState state)⟩ :
      (s : MarkedStrongState.{0}) × FiniteListing (MarkedLevelVertex s))) nodes

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_ALL_canonical_source_literal_levels_unique
    (i : Nat) (positive : 0<i) (firstBefore : i<firstDepth) (secondBefore : i<secondDepth) :
    selfcoreOriginalAncestorLiteralMLevel state valid m marked firstTerminal firstLeast first firstEnd i positive firstBefore=
      selfcoreOriginalAncestorLiteralMLevel state valid m marked secondTerminal secondLeast second secondEnd i positive secondBefore := by
  unfold selfcoreOriginalAncestorLiteralMLevel
  apply selfcore_original_source_marked_literal_level_node_congruence
  exact selfcore_original_ALL_canonical_source_nodes_unique state m firstTerminal secondTerminal firstLeast secondLeast
    first second firstEnd secondEnd i positive (by omega) (by omega)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_WHOLE_canonical_source_native_schedule_unique :
    selfcoreOriginalAncestorNativeMLevels state valid m marked firstTerminal firstLeast first firstEnd=
      selfcoreOriginalAncestorNativeMLevels state valid m marked secondTerminal secondLeast second secondEnd := by
  have depths := selfcore_original_least_terminal_source_depth_unique state m firstTerminal secondTerminal
    firstLeast secondLeast first second firstEnd secondEnd
  cases depths
  unfold selfcoreOriginalAncestorNativeMLevels
  apply congrArg List.reverse
  apply List.map_congr_left
  intro j _
  exact selfcore_original_ALL_canonical_source_literal_levels_unique state valid m marked firstTerminal secondTerminal
    firstLeast secondLeast first second firstEnd secondEnd (j.val+1) (by omega) (by have bound := j.isLt; omega) (by have bound := j.isLt; omega)

end
end ReducibleFlow.Formal

