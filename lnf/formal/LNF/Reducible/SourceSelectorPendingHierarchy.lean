module

public import LNF.Reducible.SourceSelectorPrivateDataFrames

public section

/-! Complete raw pending phase constructs AFTER hierarchy through actual
    clear/selector/window/trigger/r stores. Selector labels derive from BEFORE
    vc/predecessor/root data; current owners transport actual source effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceDeletionPending_hierarchy [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc ci frame : Nat} {root : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {nodes : List N} {source target time : Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (frameOwned : before.owners frame = some privateFrameRole) (ciOwned : before.owners ci = some privateWindowRole)
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (vcTyped : before.heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : SourceDeletionPendingRun layout.tree layout.dictionary intervals reverse pred vc ci frame source target time before after) :
    ∃ result : HybridTree N, GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  cases run with
  | none => exact ⟨tree,memory,rootRead⟩
  | different read clear triggerRead unequal =>
    have frame := privateFrameWrite_ownedTreeFrame frameOwned clear
    exact ⟨tree,graphHierarchy_afterOwnedTreeFrame memory frame,
      (ownedTreeFrame_attribute frame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead⟩
  | @lastChild cleared finalHeap child read clear triggerRead empty highWrite =>
    have first := privateFrameWrite_ownedTreeFrame frameOwned clear
    have second := ownedTreeFrame_ofHeapFrame (before := ⟨cleared,before.owners⟩) (arraySet_foreign_frame (heap := cleared) ciOwned rfl highWrite)
    have effect := nodeClock_ownedTreeFrame_trans first second
    exact ⟨tree,graphHierarchy_afterOwnedTreeFrame memory effect,
      (ownedTreeFrame_attribute effect memory.hierarchy.children.treeOwned "virtual_root").trans rootRead⟩
  | @locate cleared triggerHeap finalHeap selected child nextTrigger nextRoot oldRoot length read clear triggerRead nonempty positive oldRootRead selector storeTrigger storeRoot =>
    have first := privateFrameWrite_ownedTreeFrame frameOwned clear
    have current := graphHierarchy_afterOwnedTreeFrame memory first
    have currentRoot := (ownedTreeFrame_attribute first memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
    have currentGraph := graphInputReads_stringKeyWrite graphReads clear
    have currentVc := (stringKeyWrite_setObjectFrame vcTyped clear).trans vcTyped
    have effect := deletionEffect_privateWrite (tree := layout.tree) (children := layout.dictionary) (intervals := intervals) (reverse := reverse) (graph := graph) frameOwned clear
    have currentStorage := deletionEffect_storage storage effect
    obtain ⟨selectedNode,member,label,result,hierarchy,selectedRoot⟩ := sourceLocateNextTrigger_hierarchy currentStorage current currentRoot currentGraph currentVc real selector
    have history := sourceLocateNextTrigger_maintainedHistory currentStorage selector
    have currentOwner := maintainedHistory_oldOwners currentStorage history _ _ (effect.2 _ _ frameOwned)
    have second := privateFrameWrite_ownedTreeFrame (before := selected) currentOwner storeTrigger
    have third := privateFrameWrite_ownedTreeFrame (before := ⟨triggerHeap,selected.owners⟩) currentOwner storeRoot
    have suffix := nodeClock_ownedTreeFrame_trans second third
    exact ⟨result,graphHierarchy_afterOwnedTreeFrame hierarchy suffix,
      (ownedTreeFrame_attribute suffix hierarchy.hierarchy.children.treeOwned "virtual_root").trans selectedRoot⟩

theorem sourceDeletionPending_hierarchy_parentNil [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc ci frame : Nat} {root : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {nodes : List N} {source target time : Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree) (nilParents : ParentNilContents before.heap parents (layout.label root))
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (frameOwned : before.owners frame = some privateFrameRole) (ciOwned : before.owners ci = some privateWindowRole)
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (vcTyped : before.heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : SourceDeletionPendingRun layout.tree layout.dictionary intervals reverse pred vc ci frame source target time before after) :
    (∃ result : HybridTree N, GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root))) ∧
      ParentNilContents after.heap parents (layout.label root) :=
  ⟨sourceDeletionPending_hierarchy storage memory rootRead frameOwned ciOwned graphReads vcTyped real run,
    sourceDeletionPending_parentNil storage frameOwned memory.hierarchy.parentField nilParents run⟩

end LNF.Reducible.DfsD3
