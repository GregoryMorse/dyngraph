module

public import LNF.Reducible.SourceDeletionSubtreeNodeDomain

public section

/-! Actual subtree output supplies the next raw selector's vc domain.
    Source construction produces current storage/graph/hierarchy data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceDeletionSubtree_selectorDomain {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc : Nat} {root target : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree) (realTarget : target ≠ root)
    (registry : GraphCellRegistry before pred)
    (reads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (run : SourceDeletionSubtreeRun layout.tree (layout.label target) before vc after) :
    MaintainedBackendStorage after layout.tree layout.dictionary intervals reverse graph ∧
      GraphHierarchy after layout parents root tree ∧
      GraphInputReads after.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) ∧
      ∃ nodes : List N, after.heap vc = some (.set (encodeNodes layout.label nodes)) ∧ ∀ node ∈ nodes, node ≠ root := by
  have history := sourceDeletionSubtree_history (children := layout.dictionary) (intervals := intervals) (reverse := reverse) (graph := graph) run
  have frame : OwnedTreeFrame before after := by
    cases run with
    | call allocateVisit allocateVc loop =>
      have first := ownedTreeFrame_allocation storage.core.live allocateVisit
      have nextStorage := maintainedStorage_allocate storage allocateVisit
      have second := ownedTreeFrame_allocation nextStorage.core.live allocateVc
      have visitOwned := (allocateOwned_old_frame nextStorage.core.live (allocateOwned_new_role allocateVisit).1 allocateVc).2.trans (allocateOwned_new_role allocateVisit).1
      have vcOwned := (allocateOwned_new_role allocateVc).1
      have loopFrame : OwnedTreeFrame _ _ := fun address role owned isTree =>
        ⟨sourceCallerSubtreeLoop_addressFrame (privateAddress_notTree visitOwned owned isTree) (privateAddress_notTree vcOwned owned isTree) loop,
          (maintainedHistory_oldOwners (maintainedStorage_allocate nextStorage allocateVc) (sourceDeletionSubtreeLoop_history loop) address role owned).trans owned.symm⟩
      exact nodeClock_ownedTreeFrame_trans first (nodeClock_ownedTreeFrame_trans second loopFrame)
  exact ⟨maintainedHistory_projection storage history,graphHierarchy_afterOwnedTreeFrame memory frame,
    graphInputReads_graphPayloadFrame registry reads (sourceDeletionSubtree_graphFrame storage run),
    (ownedTreeFrame_attribute frame memory.hierarchy.children.treeOwned "virtual_root").trans rootRead,
    sourceDeletionSubtree_realNodeContents storage memory realTarget run⟩

theorem sourceDeletionSubtree_locateHierarchy [DecidableEq N] {before prepared after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph pred vc : Nat} {root target : N} {tree : HybridTree N}
    {predCells : N → Nat} {predecessors : N → List N} {source rawTarget nextTrigger nextRoot : Int}
    {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree) (realTarget : target ≠ root)
    (registry : GraphCellRegistry before pred)
    (reads : GraphInputReads before.heap ⟨layout.label,layout.label_injective,pred,predCells⟩ root predecessors)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (subtree : SourceDeletionSubtreeRun layout.tree (layout.label target) before vc prepared)
    (selector : SourceLocateNextTriggerRun layout.tree layout.dictionary intervals reverse pred vc source rawTarget trigger previousRoot prepared nextTrigger nextRoot after) :
    ∃ selected : N, layout.label selected = nextTrigger ∧ selected ≠ root ∧ ∃ result : HybridTree N,
      GraphHierarchy after layout parents root result ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  obtain ⟨currentStorage,currentMemory,currentReads,currentRoot,nodes,typed,real⟩ := sourceDeletionSubtree_selectorDomain storage memory realTarget registry reads rootRead subtree
  obtain ⟨selected,belongs,labelled,result,hierarchy,finalRoot⟩ := sourceLocateNextTrigger_hierarchy currentStorage currentMemory currentRoot currentReads typed real selector
  exact ⟨selected,labelled,real selected belongs,result,hierarchy,finalRoot⟩

end LNF.Reducible.DfsD3
