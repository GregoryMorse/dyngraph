module

public import LNF.Reducible.SourceDfsGraphInsertionFrame
import LNF.Reducible.SourceCallerDeletionReturnOperands

public section

/-! Actual insertion preserves the whole-rebuild return tuple, role14.
Receiver ownership and source cursor transitions are reused unchanged;
the frozen graph5/6 frame proofs remain intact. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N V : Type u}

@[expose] def InsertionReturnRegion : StorageRole → Prop
  | .privateStorage token => token ∈ [14]
  | _ => False

@[expose] def InsertionReturnFrame (before after : OwnedHeap) : Prop := StoredRegionFrame before after InsertionReturnRegion

private theorem insertionReturn_graphPayloadFrame_trans {before middle after : OwnedHeap}
    (first : InsertionReturnFrame before middle) (second : InsertionReturnFrame middle after) : InsertionReturnFrame before after :=
  storedRegionFrame_trans first second

private theorem insertionReturn_graphPayloadFrame_private {before after : OwnedHeap} (frame : PrivateStorageFrame before after) : InsertionReturnFrame before after := by
  intro address role owned member
  cases role <;> simp only [InsertionReturnRegion] at member
  exact frame _ _ owned

private theorem insertionReturn_graphPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) : InsertionReturnFrame before after :=
  insertionReturn_graphPayloadFrame_private (privateStorageFrame_allocation live run)

private theorem insertionReturn_graphPayloadFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role) (excluded : ¬ InsertionReturnRegion role) :
    InsertionReturnFrame before ⟨after, before.owners⟩ := by
  apply storedRegionFrame_ofRole frame
  intro other member same
  subst other
  exact excluded member

private theorem insertionReturn_graphArrayAppend_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ InsertionReturnRegion role)
    (run : arrayAppend before.heap (.reference address) value = some after) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arrayAppend, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact insertionReturn_graphPayloadFrame_role (arrayAppend_roleFrame typed owned actual) excluded

private theorem insertionReturn_graphArrayPop_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ InsertionReturnRegion role)
    (run : arrayPopLast before.heap (.reference address) = some (value, after)) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [arrayPopLast, typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl, rfl⟩ := run
  exact insertionReturn_graphPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

private theorem insertionReturn_graphStringWrite_frame {before : OwnedHeap} {after : Heap} {address : Nat} {key : String} {value : Value}
    (owned : before.owners address = some privateFrameRole)
    (run : stringKeyWrite before.heap (.reference address) key value = some after) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  exact insertionReturn_graphPayloadFrame_role (stringKeyWrite_roleFrame typed owned run) (by simp [InsertionReturnRegion, privateFrameRole])

private theorem insertionReturn_sourceSelectAndAdvance_graphFrame {before : OwnedHeap} {after : Heap} {env next : Environment} {address : Nat}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceSelectAndAdvance before.heap env = some (after, next)) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  cases childrenRead : stringKeyRead before.heap (.reference address) "children" <;>
    simp [sourceSelectAndAdvance, frameRead, childrenRead] at run
  rename_i receiver
  cases indexRead : stringKeyRead before.heap (.reference address) "idx" <;> simp [indexRead] at run
  rename_i index
  cases childRead : readSubscript before.heap receiver index <;> simp [childRead] at run
  rename_i child
  cases advance : privateFrameAdvanceHeap before.heap (.reference address) <;> simp [advance] at run
  obtain ⟨rfl, _⟩ := run
  cases previous : stringKeyRead before.heap (.reference address) "idx" <;> simp [privateFrameAdvanceHeap, previous] at advance
  rename_i value
  cases value <;> simp at advance
  exact insertionReturn_graphStringWrite_frame owned advance

private theorem insertionReturn_sourceModeStatement_graphFrame {before : OwnedHeap} {after : Heap} {env : Environment} {address : Nat} {mode : Bool}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : SourceModeStatementRun before.heap env mode after) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  cases run with
  | run treeRead actualFrame nodeRead targetRead ancestor store =>
    have same := Option.some.inj (actualFrame.symm.trans frameRead)
    rw [same] at store
    exact insertionReturn_graphStringWrite_frame owned store

private theorem insertionReturn_sourceChildrenStatement_graphFrame {before : OwnedHeap} {after : Heap} {env : Environment} {address : Nat} {buffer : Value}
    (frameRead : env "f" = some (.reference address)) (owned : before.owners address = some privateFrameRole)
    (run : sourceChildrenStatement before.heap env buffer = some after) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  exact insertionReturn_graphStringWrite_frame owned (by simpa [sourceChildrenStatement, frameRead] using run)

private theorem insertionReturn_sourcePopStatement_graphFrame {before : OwnedHeap} {after : Heap} {env : Environment} {stack : Nat}
    (stackRead : env "stack" = some (.reference stack)) (owned : before.owners stack = some privateStackRole)
    (run : sourcePopStatement before.heap env = some after) : InsertionReturnFrame before ⟨after, before.owners⟩ := by
  obtain ⟨value, actual⟩ := sourcePopStatement_trace stackRead run
  exact insertionReturn_graphArrayPop_frame owned (by simp [InsertionReturnRegion, privateStackRole]) actual

private theorem insertionReturn_sourcePushStatement_graphFrame {before after : OwnedHeap} {env : Environment} {stack address : Nat}
    (live : StorageLive before) (stackRead : env "stack" = some (.reference stack))
    (owned : before.owners stack = some privateStackRole)
    (run : sourcePushStatement before env address = some after) : InsertionReturnFrame before after := by
  cases child : env "v" <;> simp [sourcePushStatement, stackRead, child] at run
  rename_i value
  cases allocate : allocateOwned before address privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [allocate] at run
  rename_i framed
  cases append : arrayAppend framed.heap (.reference stack) (.reference address) <;> simp [append] at run
  cases run
  have first := insertionReturn_graphPayloadFrame_allocate live allocate
  have current := (allocateOwned_old_frame live owned allocate).2.trans owned
  exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_graphArrayAppend_frame current (by simp [InsertionReturnRegion, privateStackRole]) append)

private theorem insertionReturn_sourceVisitedStatement_graphFrame {layout : SourceLoopLayout N} {root target : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : sourceVisitedStatement before.storage.heap env = some after) : InsertionReturnFrame before.storage ⟨after, before.storage.owners⟩ := by
  have actual : visitedInsert before.storage.heap (.reference layout.visited) (.integer (layout.children.label top.frame.node)) = some after := by
    simpa [sourceVisitedStatement, memory.bindings.visited, nodeRead] using run
  obtain ⟨values, typed, member⟩ := memory.privateState.visited.representation
  exact insertionReturn_graphPayloadFrame_role (visitedInsert_roleFrame typed memory.privateState.visited.owned actual)
    (by simp [InsertionReturnRegion, privateVisitedRole])

private theorem insertionReturn_heapMutableClear_graphFrame [DecidableEq N] {layout : ChildLayout N} {parent : Nat} {root node : N}
    {address index : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (memory : GraphHierarchy before layout parent root tree)
    (run : HeapMutableClearRun layout root node address index before tree after result) : InsertionReturnFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step read remove rest ih =>
    have clock := treeRemoveWrite_clockFrame memory.hierarchy.children root node _ memory.rootOwner
      (graphHierarchy_parentOwner memory) memory.levelOwner remove
    have first := insertionReturn_graphPayloadFrame_private (privateStorageFrame_tree clock)
    exact insertionReturn_graphPayloadFrame_trans first (ih (graphHierarchy_afterRemove memory node _ _ remove))

private theorem insertionReturn_heapChildCopy_graphFrame {before after : OwnedHeap} {token address : Nat} {receiver : Value} {node : Int} {values : List Value}
    (live : StorageLive before) (run : HeapChildCopyRun before receiver node token address values after) : InsertionReturnFrame before after := by
  cases run with
  | copy read allocate => exact insertionReturn_graphPayloadFrame_allocate live allocate

private theorem insertionReturn_heapGraphCopy_graphFrame {before after : OwnedHeap} {address : Nat} {env : Environment} {node : Int} {values : List Value}
    (live : StorageLive before) (run : HeapGraphCopyRun before env node address values after) : InsertionReturnFrame before after := by
  cases run with
  | copy referenceRead cellRead setRead allocate => exact insertionReturn_graphPayloadFrame_allocate live allocate

private theorem insertionReturn_sourceEntryStart_graphFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceEntryStartRun before.storage env mode after next) : InsertionReturnFrame before.storage after := by
  cases run with
  | start visit time flag =>
    have first := insertionReturn_sourceVisitedStatement_graphFrame memory nodeRead visit
    have visitedMemory := sourceLoopMemory_visit memory nodeRead visit
    have second := insertionReturn_graphPayloadFrame_private (sourceEntryTimestamp_projection top.frame.node target visitedMemory.clock
      nodeRead visitedMemory.bindings.target time).2.2
    obtain ⟨timestampMemory, locals⟩ := sourceLoopMemory_entryTimestamp visitedMemory nodeRead time
    have nextFrame := (locals "f" (by decide)).trans frameRead
    have currentOwner := (timestampMemory.privateState.stack.frames top (by simp)).owned
    have third := insertionReturn_sourceModeStatement_graphFrame nextFrame currentOwner flag
    exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_graphPayloadFrame_trans second third)

private theorem insertionReturn_sourcePendingEntry_graphFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourcePendingEntryRun layout root node before.storage env tree after next result) : InsertionReturnFrame before.storage after := by
  cases run with
  | @tree head next started copied heap address values continues header pending start copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := insertionReturn_sourceEntryStart_graphFrame headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have second := insertionReturn_heapChildCopy_graphFrame startedStorage.core.live copy
      have original := (headMemory.privateState.stack.frames top (by simp)).owned
      have startedOwner : started.owners top.address = some privateFrameRole := by rw [sourceEntryStart_owners start]; exact original
      have copiedOwner := heapChildCopy_oldOwner startedStorage.core.live startedOwner copy
      have third := insertionReturn_sourceChildrenStatement_graphFrame nextFrame copiedOwner children
      exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_graphPayloadFrame_trans second third)
  | @graph head next started cleared copied result heap captureAddress address values continues header pending start capture clear nonRoot copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := insertionReturn_sourceEntryStart_graphFrame headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have second := insertionReturn_heapMutableClear_graphFrame startedMemory.hierarchy clear
      have clearedStorage := maintainedHistory_projection startedStorage (heapMutableClearRun_maintainedHistory startedStorage clear)
      have third := insertionReturn_heapGraphCopy_graphFrame clearedStorage.core.live copy
      have original := (headMemory.privateState.stack.frames top (by simp)).owned
      have clearedOwner : cleared.owners top.address = some privateFrameRole := by
        rw [heapMutableClear_owners clear, sourceEntryStart_owners start]; exact original
      have copiedOwner := heapGraphCopy_oldOwner clearedStorage.core.live clearedOwner copy
      have fourth := insertionReturn_sourceChildrenStatement_graphFrame nextFrame copiedOwner children
      exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_graphPayloadFrame_trans second (insertionReturn_graphPayloadFrame_trans third fourth))

private theorem insertionReturn_sourceEncodedReparent_graphFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root target node child oldParent : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceEncodedReparentRun layout root node child oldParent before.storage.heap env after) :
    InsertionReturnFrame before.storage ⟨after, before.storage.owners⟩ := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    exact insertionReturn_graphPayloadFrame_private (privateStorageFrame_tree
      (initialReparent_clockFrame memory.hierarchy.hierarchy.children root oldParent node child
        memory.hierarchy.rootOwner (graphHierarchy_parentOwner memory.hierarchy) memory.hierarchy.levelOwner remove add))

private theorem insertionReturn_sourceWidenStatement_graphFrame {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : Heap} {env : Environment}
    {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (childRead : env "v" = some (.integer (layout.children.label node)))
    (run : sourceWidenStatement before.storage.heap env = some after) : InsertionReturnFrame before.storage ⟨after, before.storage.owners⟩ := by
  have actual : clockWindowWidenStatement before.storage.heap env ((loopClockLayout layout).label node) = some after := by
    simpa [sourceWidenStatement, childRead, loopClockLayout] using run
  exact insertionReturn_graphPayloadFrame_role (clockWindowWiden_projection memory.clock node actual).2
    (by simp [InsertionReturnRegion, privateWindowRole])

private theorem insertionReturn_sourceLiteralTail_graphFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (initialized : top.frame.children = some nodes)
    (run : SourceLiteralTailRun layout root before.storage env tree after next result) : InsertionReturnFrame before.storage after := by
  have topMemory := memory.privateState.stack.frames top (by simp)
  cases run with
  | finish finished exit pop =>
    have privateFrame := (sourceExitTimestamp_projection top.frame.node (rest.map (fun slot => slot.frame)) memory.clock nodeRead exit).2.2
    have first := insertionReturn_graphPayloadFrame_private privateFrame
    have locals := sourceExitTimestamp_locals top.frame.node memory.clock nodeRead exit
    have currentStack := privateStack_afterFrame memory.privateState.stack privateFrame
    have second := insertionReturn_sourcePopStatement_graphFrame ((locals "stack" (by decide)).trans memory.bindings.stack) currentStack.owned pop
    exact insertionReturn_graphPayloadFrame_trans first second
  | skip finished select excluded => exact insertionReturn_sourceSelectAndAdvance_graphFrame frameRead topMemory.owned select
  | treePush finished select mode allowed push =>
    have first := insertionReturn_sourceSelectAndAdvance_graphFrame frameRead topMemory.owned select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    exact insertionReturn_graphPayloadFrame_trans first
      (insertionReturn_sourcePushStatement_graphFrame selectedMemory.live selectedMemory.bindings.stack selectedMemory.privateState.stack.owned push)
  | graphPush finished select mode allowed reparent widen push =>
    have first := insertionReturn_sourceSelectAndAdvance_graphFrame frameRead topMemory.owned select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    have actualChild := by
      cases reparent with
      | run treeRead nodeRead childRead rootRead parentField parentRead remove add => exact childRead
    have second := insertionReturn_sourceEncodedReparent_graphFrame selectedMemory reparent
    have reparentMemory := sourceLoopMemory_encodedReparent selectedMemory reparent
    have third := insertionReturn_sourceWidenStatement_graphFrame reparentMemory actualChild widen
    have widenedMemory := sourceLoopMemory_widen reparentMemory actualChild widen
    have fourth := insertionReturn_sourcePushStatement_graphFrame widenedMemory.live widenedMemory.bindings.stack widenedMemory.privateState.stack.owned push
    exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_graphPayloadFrame_trans second (insertionReturn_graphPayloadFrame_trans third fourth))

private theorem insertionReturn_sourceInitializedEffect_graphFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) : InsertionReturnFrame before.storage after := by
  obtain ⟨head, continues, header, pending, tail⟩ := sourceInitializedEffect_literalTail run
  cases slots with
  | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
      memory.privateState.stack.array, privateStackValues] at header
  | cons top rest =>
    obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
    have topMemory := headMemory.privateState.stack.frames top (by simp)
    have initialized : ∃ nodes, top.frame.children = some nodes := by
      cases children : top.frame.children with
      | none =>
        have noneRead := (privateFrame_pending_iff topMemory).mpr children
        simp [sourceFramePending, frameRead, noneRead] at pending
      | some nodes => exact ⟨nodes, rfl⟩
    obtain ⟨nodes, actual⟩ := initialized
    exact insertionReturn_sourceLiteralTail_graphFrame headMemory frameRead nodeRead actual tail

private theorem insertionReturn_sourceSuffixStep_graphFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {after : SourceTreeEnvironment N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) : InsertionReturnFrame before.storage after.storage := by
  cases run with
  | enter header nodeRead entry => exact insertionReturn_sourcePendingEntry_graphFrame storage memory entry
  | initialized effect => exact insertionReturn_sourceInitializedEffect_graphFrame memory effect

private theorem insertionReturn_sourceSuffixRun_graphFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) : InsertionReturnFrame initial after.storage := by
  induction run with
  | refl => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @tail before after previous step ih =>
    obtain ⟨state, stateSlots, actual, currentMemory, targetFrame, phase⟩ := sourceHybridRun_projection memory different parent initialFalse previous
    have history : SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial state.storage := by
      simpa [actual] using sourceSuffixRun_sourceHistory storage memory different parent initialFalse previous
    have current := sourceMaintainedHistory_projection storage history
    have currentStep : SourceSuffixStep layout root ⟨state.storage, before.env, before.tree⟩ after := by simpa [actual] using step
    have first : InsertionReturnFrame initial state.storage := by simpa [actual] using ih
    exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_sourceSuffixStep_graphFrame current currentMemory currentStep)

private theorem insertionReturn_sourceLiteralBodyRun_graphFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceLiteralBodyStep layout root) ⟨initial, env, tree⟩ after) : InsertionReturnFrame initial after.storage :=
  insertionReturn_sourceSuffixRun_graphFrame storage memory different parent initialFalse (sourceLiteralBodyRun_phases memory different parent initialFalse run)

private theorem insertionReturn_sourceVisitedStart_graphFrame {before after : OwnedHeap} {env next : Environment} {address : Nat}
    (live : StorageLive before)
    (run : sourceVisitedStartStatement before env address = some (after, next)) : InsertionReturnFrame before after := by
  cases allocate : allocateOwned before address privateVisitedRole (.set []) <;> simp [sourceVisitedStartStatement, allocate] at run
  obtain ⟨rfl, _⟩ := run
  exact insertionReturn_graphPayloadFrame_allocate live allocate

private theorem insertionReturn_sourceStackStart_graphFrame {before after : OwnedHeap} {env next : Environment} {frameAddress stackAddress : Nat}
    (live : StorageLive before)
    (run : sourceStackStartStatement before env frameAddress stackAddress = some (after, next)) : InsertionReturnFrame before after := by
  cases node : env "u" <;> simp [sourceStackStartStatement, node] at run
  rename_i value
  cases frame : allocateOwned before frameAddress privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [frame] at run
  rename_i framed
  cases stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) <;> simp [stack] at run
  obtain ⟨rfl, _⟩ := run
  exact insertionReturn_graphPayloadFrame_trans (insertionReturn_graphPayloadFrame_allocate live frame)
    (insertionReturn_graphPayloadFrame_allocate (allocateOwned_live live frame) stack)

private theorem insertionReturn_sourceOuterStart_graphFrame [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {after : SourceTreeEnvironment N}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceOuterStartRun layout root source target before env tree after) : InsertionReturnFrame before after.storage := by
  cases run with
  | start visit guard lca window reparent time call =>
    have first := insertionReturn_sourceVisitedStart_graphFrame memory.live visit
    have visitedMemory := (sourceVisitedStart_projection memory visit).1
    cases window with
    | build referenceRead sourceRead targetRead allocate =>
      have second := insertionReturn_graphPayloadFrame_allocate visitedMemory.live allocate
      have windowMemory := sourceOuter_allocate visitedMemory allocate
      cases reparent with
      | run treeRead sourceRead targetRead rootRead parentField parentRead remove add =>
        have third := insertionReturn_graphPayloadFrame_private (privateStorageFrame_tree
          (initialReparent_clockFrame windowMemory.hierarchy.hierarchy.children root _ source target
            windowMemory.hierarchy.rootOwner (graphHierarchy_parentOwner windowMemory.hierarchy) windowMemory.hierarchy.levelOwner remove add))
        exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_graphPayloadFrame_trans second third)

private theorem insertionReturn_sourceLiteralHybridCall_graphFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N} {clock : HybridClock N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) : InsertionReturnFrame before.storage after.storage := by
  cases run with
  | call stack body exit =>
    have first := insertionReturn_sourceStackStart_graphFrame memory.live stack
    have current := maintainedHistory_projection storage (sourceStackStart_maintainedHistory stack)
    have stackMemory := sourceCallee_stack_projection memory stack
    exact insertionReturn_graphPayloadFrame_trans first (insertionReturn_sourceLiteralBodyRun_graphFrame current stackMemory different parent initialFalse body)

theorem insertionReturn_sourceInsertionLiteral_graphFrame [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) : InsertionReturnFrame before after.storage := by
  cases run with
  | returned visit guard => exact insertionReturn_sourceVisitedStart_graphFrame memory.live visit
  | active startup call =>
    have first := insertionReturn_sourceOuterStart_graphFrame memory startup
    have starts := sourceOuterStart_maintainedHistory storage startup
    obtain ⟨startNode, callee, different, parent, initialFalse, forward, notOld⟩ := sourceOuterStart_jungle_projection memory parents pre post startup
    exact insertionReturn_graphPayloadFrame_trans first
      (insertionReturn_sourceLiteralHybridCall_graphFrame (maintainedHistory_projection storage starts) callee different parent initialFalse call)

end LNF.Reducible.DfsD3
