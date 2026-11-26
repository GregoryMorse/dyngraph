module

public import LNF.Reducible.SourceSelectorNodeDecoding

public section

/-! Actual cache and raw selected tuple produce semantic trigger/parent labels;
    SAME read/remove/ordered-add/LCA callee constructs AFTER hierarchy. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceLocateNextTrigger_hierarchy [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc : Nat} {root : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {nodes : List N}
    {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (vcTyped : before.heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : SourceLocateNextTriggerRun layout.tree layout.dictionary intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    ∃ selected : N, selected ∈ nodes ∧ layout.label selected = nextTrigger ∧ ∃ result : HybridTree N,
      GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  cases run with
  | @locate cached removed afterHeap cache selected previous parent sourceRoot dictionary returnedRoot cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    have objectFrame := allocateOwned_existingObjects cacheAllocate
    have treeFrame := ownedTreeFrame_allocation storage.core.live cacheAllocate
    have current := graphHierarchy_afterOwnedTreeFrame memory treeFrame
    have currentStorage := maintainedStorage_allocate storage cacheAllocate
    have currentRoot := (ownedTreeFrame_attribute treeFrame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
    have currentGraph := graphInputReads_existingObjects graphReads objectFrame
    have currentVc := (objectFrame vc _ vcTyped).trans vcTyped
    obtain ⟨selectedNode,selectedParent,member,selectedLabel,parentLabel⟩ := deletionLocateCandidate_decoded currentGraph currentRoot currentVc real selection
    have actualParentRead : readSubscript cached.heap dictionary (.integer (layout.label selectedNode)) = some (.integer parent) := by simpa [selectedLabel] using parentRead
    have actualRemove : SourceDefaultTreeRemoveEdgeRun cached.heap layout.tree parent (layout.label selectedNode) sourceRoot removed := by simpa [selectedLabel] using remove
    have actualAdd : SourceDefaultOrderedTreeAddRun (if previous = selected.parent then .first else .after previous)
      removed layout.tree (layout.label selectedParent) (layout.label selectedNode) sourceRoot afterHeap := by simpa [selectedLabel,parentLabel] using add
    obtain ⟨oldParent,oldRead,index,hierarchy,finalRoot⟩ := sourceOrderedReparent_hierarchy currentStorage current currentRoot parentField actualParentRead actualRemove actualAdd
    exact ⟨selectedNode,member,selectedLabel,_,hierarchy,finalRoot⟩

theorem sourceLocateNextTrigger_hierarchy_parentNil [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc : Nat} {root : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {nodes : List N}
    {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (nilParents : ParentNilContents before.heap parents (layout.label root))
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (graphReads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (vcTyped : before.heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : SourceLocateNextTriggerRun layout.tree layout.dictionary intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    (∃ selected : N, selected ∈ nodes ∧ layout.label selected = nextTrigger ∧ ∃ result : HybridTree N,
      GraphHierarchy after layout parents root result ∧ readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root))) ∧
      ParentNilContents after.heap parents (layout.label root) :=
  ⟨sourceLocateNextTrigger_hierarchy storage memory rootRead graphReads vcTyped real run,
    sourceLocateNextTrigger_parentNil storage memory.hierarchy.parentField nilParents run⟩

end LNF.Reducible.DfsD3
