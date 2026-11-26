module

public import LNF.Reducible.SourceDfsPendingEntryStart

public section

/-! Actual live mutable clear, arbitrary-payload fresh Tree/graph copy, and
    subsequent children store construct current source memory. No correct
    after snapshot or fully-cleared family is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceLoopMemory_allocate {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : OwnedHeap} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {address : Nat} {role : StorageRole} {object : Object}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : allocateOwned before.storage address role object = some after) :
    SourceLoopMemory layout root target successors ⟨after, before.control, before.buffers⟩ env tree slots := by
  have privateFrame := privateStorageFrame_allocation memory.live run
  have treeFrame := ownedTreeFrame_allocation memory.live run
  exact ⟨allocateOwned_live memory.live run, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    privateHybrid_afterFrame memory.privateState privateFrame,
    ⟨clockEvent_afterAllocation memory.live memory.clock.events run,
      clockWindow_afterAllocation memory.live memory.clock.ci run, memory.clock.bindings⟩,
    graphSource_afterFrame memory.graph privateFrame,
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.bindings⟩

theorem heapMutableClear_attributeFrame [DecidableEq N] {layout : ChildLayout N} {root node : N}
    {address index : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (run : HeapMutableClearRun layout root node address index before tree after result) (name : String) :
    readAttribute after.heap (.reference layout.tree) name = readAttribute before.heap (.reference layout.tree) name := by
  induction run with
  | done => rfl
  | step read remove rest ih => exact ih.trans (treeRemoveWrite_attribute_frame name remove)

theorem sourceLoopMemory_clear [DecidableEq N] {layout : SourceLoopLayout N} {root source target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)} {address : Nat}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (targetParent : tree.parent target = some source) (notSource : node ≠ source)
    (capture : ChildIteratorCapture before.storage.heap (.reference layout.children.tree) (layout.children.label node) address)
    (run : HeapMutableClearRun layout.children root node address 0 before.storage tree after result) :
    SourceLoopMemory layout root target successors ⟨after, before.control, before.buffers⟩ env result slots ∧
      TargetEdgeFrame tree result target := by
  obtain ⟨live, hierarchy, targetFrame, clockFrame, owners⟩ :=
    heapMutableClear_captured_preserves memory.live memory.hierarchy targetParent notSource capture run
  have afterEq : (⟨after.heap, before.storage.owners⟩ : OwnedHeap) = after := by rw [← owners]
  have privateFrame : PrivateStorageFrame before.storage after := by
    rw [← afterEq]
    exact privateStorageFrame_tree clockFrame
  have clock : SourceClockMemory after env (loopClockLayout layout) layout.window before.control.clock := by
    rw [← afterEq]
    exact sourceClock_afterTreeFrame memory.clock clockFrame
  exact ⟨⟨live, hierarchy, privateHybrid_afterFrame memory.privateState privateFrame, clock,
    graphSource_afterFrame memory.graph privateFrame,
    (heapMutableClear_attributeFrame run "virtual_root").trans memory.rootRead, memory.bindings⟩, targetFrame⟩

theorem treeCopy_actualValues {before after : OwnedHeap} {layout : ChildLayout N} {tree : HybridTree N}
    {node : N} {address parentAddress : Nat} {values : List Value}
    (memory : HierarchyMemory before layout parentAddress tree)
    (run : HeapChildCopyRun before (.reference layout.tree) (layout.label node) 1 address values after) :
    values = encodeNodes layout.label (tree.children node) := by
  cases run with
  | copy read allocate => exact childSnapshotRead_contents memory.children node values read

theorem sourceLoopMemory_treeCopy {layout : SourceLoopLayout N} {root target node : N} {successors : N → List N}
    {before : HeapHybridState N} {after : OwnedHeap} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {address : Nat} {values : List Value}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : HeapChildCopyRun before.storage (.reference layout.children.tree) (layout.children.label node) 1 address values after) :
    SourceLoopMemory layout root target successors ⟨after, before.control, before.buffers⟩ env tree slots ∧
      PrivateBufferMemory after layout.children.label (some (tree.children node)) (some address) := by
  cases run with
  | copy read allocate =>
    have valuesEq := childSnapshotRead_contents memory.hierarchy.hierarchy.children node values read
    have actual : allocateOwned before.storage address privateBufferRole
        (.array (encodeNodes layout.children.label (tree.children node))) = some after := by
      simpa [valuesEq, privateBufferRole, encodedChildren] using allocate
    obtain ⟨owned, array⟩ := allocateOwned_new_role actual
    exact ⟨sourceLoopMemory_allocate memory allocate, .initialized array owned⟩

theorem sourceLoopMemory_graphCopy {layout : SourceLoopLayout N} {root target node : N} {successors : N → List N}
    {before : HeapHybridState N} {after : OwnedHeap} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {address : Nat} {values : List Value}
    (memory : SourceLoopMemory layout root target successors before env tree slots) (nonRoot : node ≠ root)
    (run : HeapGraphCopyRun before.storage env (layout.children.label node) address values after) :
    SourceLoopMemory layout root target successors ⟨after, before.control, before.buffers⟩ env tree slots ∧
      PrivateBufferMemory after layout.children.label (some (successors node)) (some address) := by
  have buffer := graphCopy_actualBuffer memory.graph nonRoot memory.bindings.graph run
  cases run with
  | copy referenceRead cellRead setRead allocate => exact ⟨sourceLoopMemory_allocate memory allocate, buffer⟩

@[expose] def sourceChildrenStatement (heap : Heap) (env : Environment) (buffer : Value) : Option Heap := do
  let frame ← env "f"
  stringKeyWrite heap frame "children" buffer

@[expose] def initializedLoopState (before : HeapHybridState N) (top : PrivateFrameSlot N) (rest : List (PrivateFrameSlot N))
    (nodes : List N) (address : Nat) (after : Heap) : HeapHybridState N :=
  ⟨⟨after, before.storage.owners⟩,
    { before.control with stack := (initializedPrivateSlot top nodes address).frame :: rest.map (fun slot => slot.frame) },
    some address :: rest.map (fun slot => slot.buffer)⟩

theorem sourceLoopMemory_children {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N} {address : Nat}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (buffer : PrivateBufferMemory before.storage layout.children.label (some nodes) (some address))
    (frameRead : env "f" = some (.reference top.address))
    (run : sourceChildrenStatement before.storage.heap env (.reference address) = some after) :
    SourceLoopMemory layout root target successors (initializedLoopState before top rest nodes address after)
      env tree (initializedPrivateSlot top nodes address :: rest) := by
  have write : stringKeyWrite before.storage.heap (.reference top.address) "children" (.reference address) = some after := by
    simpa [sourceChildrenStatement, frameRead] using run
  have topMemory := memory.privateState.stack.frames top (by simp)
  obtain ⟨entries, order, typed⟩ := topMemory.typed
  have roleFrame := stringKeyWrite_roleFrame typed topMemory.owned write
  have treeFrame := ownedTreeFrame_ofRole (by rfl) roleFrame
  have live : StorageLive ⟨after, before.storage.owners⟩ := by
    rw [stringKeyWrite_result typed write]
    exact replaceObject_storageLive _ _ memory.live
  exact ⟨live, graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    ⟨privateStack_initialize nodes address memory.privateState.stack buffer write,
      privateVisited_afterRoleFrame memory.privateState.visited roleFrame (by decide), rfl, rfl⟩,
    sourceClock_afterPrivateRole memory.clock 0 (by decide) roleFrame,
    graphSource_afterRoleFrame memory.graph roleFrame (by decide) (by decide),
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.bindings⟩

end LNF.Reducible.DfsD3
