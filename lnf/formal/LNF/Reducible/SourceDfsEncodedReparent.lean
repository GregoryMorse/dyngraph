module

public import LNF.Reducible.SourceDfsActualPrefix

public section

/-! Source reparent arguments are encoded actual before reads. The complete
    SAME remove/add calls compute the resulting pure tree; its shape or memory
    is not accepted as an after-certificate in suffix execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

inductive SourceEncodedReparentRun (layout : SourceLoopLayout N) (root node child oldParent : N)
    (heap : Heap) (env : Environment) : Heap → Prop where
  | run {middle after : Heap}
      (treeRead : env "dfs_tree" = some (.reference layout.children.tree))
      (nodeRead : env "u" = some (.integer (layout.children.label node)))
      (childRead : env "v" = some (.integer (layout.children.label child)))
      (rootRead : readAttribute heap (.reference layout.children.tree) "virtual_root" = some (.integer (layout.children.label root)))
      (parentField : readAttribute heap (.reference layout.children.tree) "pred" = some (.reference layout.parent))
      (parentRead : readSubscript heap (.reference layout.parent) (.integer (layout.children.label child)) =
        some (.integer (layout.children.label oldParent)))
      (remove : TreeRemoveWriteRun heap (.reference layout.children.tree) (layout.children.label oldParent)
        (layout.children.label child) (layout.children.label root) middle)
      (add : TreeAddWriteRun middle (.reference layout.children.tree) (layout.children.label node)
        (layout.children.label child) (layout.children.label root) after) :
      SourceEncodedReparentRun layout root node child oldParent heap env after

theorem sourceEncodedReparent_forget {layout : SourceLoopLayout N} {root node child oldParent : N}
    {heap after : Heap} {env : Environment}
    (run : SourceEncodedReparentRun layout root node child oldParent heap env after) :
    SourceReparentStatementRun heap env after := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    exact .run treeRead nodeRead childRead rootRead parentField parentRead remove add

theorem sourceLoopMemory_encodedReparent [DecidableEq N] {layout : SourceLoopLayout N}
    {root target node child oldParent : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceEncodedReparentRun layout root node child oldParent before.storage.heap env after) :
    SourceLoopMemory layout root target successors
      ⟨⟨after, before.storage.owners⟩, before.control, before.buffers⟩ env
      (reparentedHierarchy tree root oldParent node child) slots := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    have currentParent := graphReparent_parentRead memory.hierarchy child oldParent parentRead
    have hierarchy := graphHierarchy_afterReparent memory.hierarchy oldParent node child currentParent _ _ remove add
    have live := treeAddWrite_storageLive (treeRemoveWrite_storageLive memory.live remove) add
    have clockFrame := initialReparent_clockFrame memory.hierarchy.hierarchy.children root oldParent node child
      memory.hierarchy.rootOwner (graphHierarchy_parentOwner memory.hierarchy) memory.hierarchy.levelOwner remove add
    have privateFrame := privateStorageFrame_tree clockFrame
    have rootFrame := (treeAddWrite_attribute_frame "virtual_root" add).trans
      (treeRemoveWrite_attribute_frame "virtual_root" remove)
    exact ⟨live, hierarchy, privateHybrid_afterFrame memory.privateState privateFrame,
      sourceClock_afterTreeFrame memory.clock clockFrame, graphSource_afterFrame memory.graph privateFrame,
      rootFrame.trans memory.rootRead, memory.bindings⟩

end LNF.Reducible.DfsD3
