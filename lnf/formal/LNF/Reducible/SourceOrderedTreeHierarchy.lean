module

public import LNF.Reducible.SourceOrderedTreeChildMemory

public section

/-! The literal ordered Tree guard derives current unparented target; actual
    first/index+1 child writes and parent overwrite construct AFTER hierarchy. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def orderedAddedHierarchy [DecidableEq N] (tree : HybridTree N) (root source target : N) (index : Nat) : HybridTree N :=
  ⟨changedParent tree.parent target source,orderedAddNodeChildren tree.children root source target index⟩

theorem sourceOrderedTreeAdd_unparented {before : OwnedHeap} {after : Heap} {layout : ChildLayout N} {parents : Nat}
    {root source target : N} {tree : HybridTree N} {method : OrderedTreeInsertion}
    (memory : GraphHierarchy before layout parents root tree)
    (run : SourceDefaultOrderedTreeAddRun method before.heap layout.tree (layout.label source) (layout.label target) (layout.label root) after) :
    tree.parent target = some root := by
  have header : Nonempty (TreeAddHeader before.heap (.reference layout.tree) (layout.label target) (layout.label root)) := by
    cases run with
    | virtualReturn header => exact ⟨header⟩
    | realReturn header => exact ⟨header⟩
  obtain ⟨actual⟩ := header
  have same := Option.some.inj (actual.parentRead.symm.trans memory.hierarchy.parentField)
  have read := actual.unparented
  rw [same] at read
  exact graphReparent_parentRead memory target root read

theorem sourceOrderedTreeAdd_hierarchy [DecidableEq N] {before : OwnedHeap} {after : Heap} {layout : ChildLayout N} {parents intervals reverse graph : Nat}
    {root source target : N} {tree : HybridTree N} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (run : SourceDefaultOrderedTreeAddRun method before.heap layout.tree (layout.label source) (layout.label target) (layout.label root) after) :
    ∃ index, GraphHierarchy ⟨after,before.owners⟩ layout parents root (orderedAddedHierarchy tree root source target index) := by
  have unparented := sourceOrderedTreeAdd_unparented memory run
  have realTarget : target ≠ root := by intro same; rw [same,memory.rootNil] at unparented; cases unparented
  obtain ⟨index,children,rootMember⟩ := sourceOrderedTreeAdd_childMemory memory.hierarchy.children memory.rootOwner (graphHierarchy_parentOwner memory) run
  have guarantees := orderedAddCoreChildren_consistent_unique memory.consistent memory.unique root source target index unparented rootMember
  rw [encoded_orderedAddNodeChildren] at children guarantees
  obtain ⟨view,address⟩ := graphHierarchy_parentView memory
  have reads := graphHierarchy_parentEntries memory view address
  have anchor : view.entries (layout.label root) = some .none := by simpa [memory.rootNil,sourceNodeValue] using reads root
  obtain ⟨next,nextAddress,effect⟩ := sourceOrderedTreeAdd_parent view run
  have afterAddress := nextAddress.trans address
  have typed := sourceOrderedTreeAdd_levelTyped view anchor memory.levelTyped run
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
  have objectFrame := sourceOrderedTreeAdd_attributeFrame storage treeTyped run
  have attributeFrame : ∀ name, readAttribute after (.reference layout.tree) name = readAttribute before.heap (.reference layout.tree) name := by
    intro name
    simp only [readAttribute,objectFrame]
  refine ⟨index,?_⟩
  refine {
    hierarchy := ⟨children,?_,parentOverwrite_reads view next address afterAddress reads target source effect,memory.hierarchy.parentOwner⟩
    parentTyped := ⟨next.entries,next.order,by simpa [afterAddress] using next.dictionary⟩
    consistent := guarantees.1, unique := guarantees.2, rootNil := ?_, levelTyped := typed
    rootOwner := fieldStorageOwner_afterReadFrame memory.rootOwner (attributeFrame "root_succ")
    levelOwner := fieldStorageOwner_afterReadFrame memory.levelOwner (attributeFrame "level") }
  · simpa [afterAddress] using next.fieldRead
  · simp [orderedAddedHierarchy,changedParent,Ne.symm realTarget,memory.rootNil]

theorem sourceOrderedReparent_hierarchy [DecidableEq N] {before : OwnedHeap} {removed after : Heap} {layout : ChildLayout N}
    {parents intervals reverse graph : Nat} {root source target : N} {tree : HybridTree N}
    {dictionary : Value} {oldParent sourceRoot : Int} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (parentField : readAttribute before.heap (.reference layout.tree) "pred" = some dictionary)
    (parentRead : readSubscript before.heap dictionary (.integer (layout.label target)) = some (.integer oldParent))
    (remove : SourceDefaultTreeRemoveEdgeRun before.heap layout.tree oldParent (layout.label target) sourceRoot removed)
    (add : SourceDefaultOrderedTreeAddRun method removed layout.tree (layout.label source) (layout.label target) sourceRoot after) :
    ∃ previous : N, tree.parent target = some previous ∧ ∃ index,
      GraphHierarchy ⟨after,before.owners⟩ layout parents root
        (orderedAddedHierarchy (removedHierarchy tree root previous target) root source target index) ∧
      readAttribute after (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  obtain ⟨previous,previousParent,previousLabel⟩ := sourceCandidateParent_decoded memory parentField parentRead
  have rootLabel : sourceRoot = layout.label root := Value.integer.inj (Option.some.inj ((sourceTreeRemoveEdge_rootRead remove).symm.trans rootRead))
  have actualRemove : SourceDefaultTreeRemoveEdgeRun before.heap layout.tree (layout.label previous) (layout.label target) (layout.label root) removed := by simpa [previousLabel,rootLabel] using remove
  have writes : TreeRemoveWriteRun before.heap (.reference layout.tree) (layout.label previous) (layout.label target) (layout.label root) removed := by
    cases actualRemove with
    | returned body depthFalse checkFalse => exact .run body (.done _)
  have current := graphHierarchy_afterRemove memory previous target removed writes
  have history := sourceTreeRemoveEdge_history storage remove
  have currentStorage := maintainedHistory_projection storage history
  have actualAdd : SourceDefaultOrderedTreeAddRun method removed layout.tree (layout.label source) (layout.label target) (layout.label root) after := by simpa [rootLabel] using add
  obtain ⟨index,result⟩ := sourceOrderedTreeAdd_hierarchy currentStorage current actualAdd
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := currentStorage.core.fields.attributes
  have attributeFrame := sourceOrderedTreeAdd_attributeFrame currentStorage treeTyped add
  have currentRoot := (treeRemoveWrite_attribute_frame "virtual_root" writes).trans rootRead
  have finalRoot : readAttribute after (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
    simpa only [readAttribute,attributeFrame] using currentRoot
  exact ⟨previous,previousParent,index,result,finalRoot⟩

end LNF.Reducible.DfsD3
