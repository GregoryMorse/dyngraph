module

public import LNF.Reducible.SourceDeletionLcaLabels

public section

/-! Raw selector trigger and actual returned LCA root labels from BEFORE
    vc/predecessor/hierarchy and optional-root inputs. No returned label oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem optionalLabel_getD (label : N → Int) (value : Option N) (fallback : N) :
    (value.map label).getD (label fallback) = label (value.getD fallback) := by
  cases value <;> rfl

theorem sourceLocateNextTrigger_controlLabels [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc : Nat} {root source : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {nodes : List N}
    {target nextTrigger nextRoot : Int} {trigger : Option Int} {previousRoot : Option N}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (reads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (vcTyped : before.heap vc = some (.set (encodeNodes layout.label nodes))) (real : ∀ node ∈ nodes, node ≠ root)
    (run : SourceLocateNextTriggerRun layout.tree layout.dictionary intervals reverse pred vc (layout.label source) target
      trigger (previousRoot.map layout.label) before nextTrigger nextRoot after) :
    ∃ selected selectedRoot : N, selected ∈ nodes ∧ layout.label selected = nextTrigger ∧
      layout.label selectedRoot = nextRoot ∧ ∃ result : HybridTree N,
      GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  cases run with
  | @locate cached removed afterHeap cache selected previous parent sourceRoot dictionary returnedRoot cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    have treeFrame := ownedTreeFrame_allocation storage.core.live cacheAllocate
    have current := graphHierarchy_afterOwnedTreeFrame memory treeFrame
    have currentStorage := maintainedStorage_allocate storage cacheAllocate
    have currentRoot := (ownedTreeFrame_attribute treeFrame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead
    have currentReads := graphInputReads_existingObjects reads (allocateOwned_existingObjects cacheAllocate)
    have currentVc := (allocateOwned_existingObjects cacheAllocate vc _ vcTyped).trans vcTyped
    obtain ⟨selectedNode,selectedParent,belongs,selectedLabel,parentLabel⟩ := deletionLocateCandidate_decoded currentReads currentRoot currentVc real selection
    have actualRead : readSubscript cached.heap dictionary (.integer (layout.label selectedNode)) = some (.integer parent) := by simpa only [selectedLabel] using parentRead
    have actualRemove : SourceDefaultTreeRemoveEdgeRun cached.heap layout.tree parent (layout.label selectedNode) sourceRoot removed := by simpa only [selectedLabel] using remove
    have actualAdd : SourceDefaultOrderedTreeAddRun (if previous = selected.parent then .first else .after previous)
        removed layout.tree (layout.label selectedParent) (layout.label selectedNode) sourceRoot afterHeap := by
      simpa only [selectedLabel,parentLabel] using add
    obtain ⟨oldParent,oldRead,index,hierarchy,finalRoot⟩ := sourceOrderedReparent_hierarchy currentStorage current currentRoot parentField actualRead actualRemove actualAdd
    have actualLca : HeapTreeLcaRun afterHeap (.reference layout.tree)
        (.integer (layout.label (previousRoot.getD source))) (.integer (layout.label selectedParent)) (.integer nextRoot) := by
      simpa only [optionalLabel_getD,parentLabel] using lca
    obtain ⟨path,resultRoot,labelled,collect,seek⟩ := graphHierarchy_lcaDecoded hierarchy finalRoot actualLca
    exact ⟨selectedNode,resultRoot,belongs,selectedLabel,labelled,_,hierarchy,finalRoot⟩

end LNF.Reducible.DfsD3
