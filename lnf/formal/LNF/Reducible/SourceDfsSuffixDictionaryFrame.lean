module

public import LNF.Reducible.SourceDfsEntryDictionaryFrame
import LNF.Reducible.SourceDfsRegistryDictionaryFrame

public section

/-! Exact child/interval dictionary protection through the actual literal tail
and source suffix loop; actual projected prefixes supply current metadata. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

private theorem select_dictionaryFrame {heap after : Heap} {env next : Environment}
    {frame dictionary : Nat} {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (frameRead : env "f" = some (.reference frame))
    (run : sourceSelectAndAdvance heap env = some (after, next)) : after dictionary = heap dictionary := by
  cases childrenRead : stringKeyRead heap (.reference frame) "children" <;>
    simp [sourceSelectAndAdvance, frameRead, childrenRead] at run
  rename_i receiver
  cases indexRead : stringKeyRead heap (.reference frame) "idx" <;> simp [indexRead] at run
  rename_i index
  cases childRead : readSubscript heap receiver index <;> simp [childRead] at run
  rename_i child
  cases advance : privateFrameAdvanceHeap heap (.reference frame) <;> simp [advance] at run
  obtain ⟨rfl, _⟩ := run
  cases previous : stringKeyRead heap (.reference frame) "idx" <;> simp [privateFrameAdvanceHeap, previous] at advance
  rename_i value
  cases value <;> simp at advance
  exact stringKeyWrite_dictionaryObjectFrame typed advance

private theorem push_dictionaryFrame {before after : OwnedHeap} {env : Environment}
    {stack address dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (live : StorageLive before) (typed : before.heap dictionary = some (.dictionary entries order))
    (owned : before.owners dictionary = some role) (stackRead : env "stack" = some (.reference stack))
    (run : sourcePushStatement before env address = some after) : after.heap dictionary = before.heap dictionary := by
  cases child : env "v" <;> simp [sourcePushStatement, stackRead, child] at run
  rename_i value
  cases allocate : allocateOwned before address privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [allocate] at run
  rename_i framed
  cases append : arrayAppend framed.heap (.reference stack) (.reference address) <;> simp [append] at run
  cases run
  have first := (allocateOwned_old_frame live owned allocate).1
  exact (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)).trans first

private theorem encodedReparent_dictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root target node child oldParent : N} {successors : N → List N}
    {before : HeapHybridState N} {after : Heap} {env : Environment} {tree : HybridTree N} {slots : List (PrivateFrameSlot N)}
    {dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.storage.heap dictionary = some (.dictionary entries order))
    (owned : before.storage.owners dictionary = some role)
    (notParent : role ≠ .parentDictionary) (notLevel : role ≠ .levelDictionary)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceEncodedReparentRun layout root node child oldParent before.storage.heap env after) :
    after dictionary = before.storage.heap dictionary := by
  cases run with
  | run treeRead nodeRead childRead rootRead parentField parentRead remove add =>
    have parentOwner := graphHierarchy_parentOwner memory.hierarchy
    have levelOwner := memory.hierarchy.levelOwner
    have first := treeRemoveWrite_registryDictionaryFrame typed owned notParent notLevel parentOwner levelOwner remove
    have currentParent := fieldStorageOwner_afterReadFrame parentOwner (treeRemoveWrite_attribute_frame "pred" remove)
    have currentLevel := fieldStorageOwner_afterReadFrame levelOwner (treeRemoveWrite_attribute_frame "level" remove)
    exact (treeAddWrite_registryDictionaryFrame (first.trans typed) owned notParent notLevel currentParent currentLevel add).trans first

theorem sourceLiteralTail_registryDictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    {dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.storage.heap dictionary = some (.dictionary entries order))
    (owned : before.storage.owners dictionary = some role)
    (notReverse : role ≠ .reverseDictionary) (notParent : role ≠ .parentDictionary)
    (notLevel : role ≠ .levelDictionary) (notWindow : role ≠ privateWindowRole)
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (initialized : top.frame.children = some nodes)
    (run : SourceLiteralTailRun layout root before.storage env tree after next result) :
    after.heap dictionary = before.storage.heap dictionary := by
  cases run with
  | finish finished exit pop =>
    obtain ⟨clock, optional, privateFrame⟩ := sourceExitTimestamp_projection top.frame.node (rest.map (fun slot => slot.frame)) memory.clock nodeRead exit
    obtain ⟨storage⟩ := memory.clock.events.storage
    have first := optionalTimestamp_registryDictionaryFrame (before := before.storage) typed owned notReverse storage optional
    have locals := sourceExitTimestamp_locals top.frame.node memory.clock nodeRead exit
    obtain ⟨value, actual⟩ := sourcePopStatement_trace ((locals "stack" (by decide)).trans memory.bindings.stack) pop
    exact (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation actual) _ _ _ (first.trans typed)).trans first
  | skip finished select excluded => exact select_dictionaryFrame typed frameRead select
  | treePush finished select mode allowed push =>
    have first := select_dictionaryFrame typed frameRead select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    exact (push_dictionaryFrame selectedMemory.live (first.trans typed) owned selectedMemory.bindings.stack push).trans first
  | @graphPush next selectedHeap reparented widened address after node encodedChild oldParent finished select mode allowed reparent widen push =>
    have first := select_dictionaryFrame typed frameRead select
    obtain ⟨child, selected, childRead, selectedMemory, filter, nodeFrame⟩ := sourceLoopMemory_selection memory initialized frameRead select
    have actualChild := by
      cases reparent with
      | run treeRead nodeRead childRead rootRead parentField parentRead remove add => exact childRead
    have second := encodedReparent_dictionaryFrame (before := advancedHeapHybrid before top rest selectedHeap) (first.trans typed) owned notParent notLevel selectedMemory reparent
    have reparentMemory := sourceLoopMemory_encodedReparent selectedMemory reparent
    have actual : clockWindowWidenStatement reparented next ((loopClockLayout layout).label encodedChild) = some widened := by
      simpa [sourceWidenStatement, actualChild, loopClockLayout] using widen
    have third := (clockWindowWiden_projection reparentMemory.clock encodedChild actual).2 dictionary role owned notWindow
    have widenedMemory := sourceLoopMemory_widen reparentMemory actualChild widen
    have fourth := push_dictionaryFrame widenedMemory.live (third.trans (second.trans (first.trans typed))) owned widenedMemory.bindings.stack push
    exact fourth.trans (third.trans (second.trans first))

theorem sourceInitializedEffect_registryDictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    {dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.storage.heap dictionary = some (.dictionary entries order))
    (owned : before.storage.owners dictionary = some role)
    (notReverse : role ≠ .reverseDictionary) (notParent : role ≠ .parentDictionary)
    (notLevel : role ≠ .levelDictionary) (notWindow : role ≠ privateWindowRole)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceInitializedEffectRun layout root before.storage env tree after next result) :
    after.heap dictionary = before.storage.heap dictionary := by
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
    exact sourceLiteralTail_registryDictionaryFrame typed owned notReverse notParent notLevel notWindow headMemory frameRead nodeRead actual tail

private theorem step_dictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)} {after : SourceTreeEnvironment N}
    {dictionary : Nat} {role : StorageRole} {entries : Int → Option Value} {order : List Int}
    (typed : before.storage.heap dictionary = some (.dictionary entries order))
    (owned : before.storage.owners dictionary = some role)
    (notReverse : role ≠ .reverseDictionary) (notParent : role ≠ .parentDictionary)
    (notLevel : role ≠ .levelDictionary) (notWindow : role ≠ privateWindowRole)
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourceSuffixStep layout root ⟨before.storage, env, tree⟩ after) :
    after.storage.heap dictionary = before.storage.heap dictionary := by
  cases run with
  | enter header nodeRead entry => exact sourcePendingEntry_registryDictionaryFrame typed owned notReverse notParent notLevel storage memory entry
  | initialized effect => exact sourceInitializedEffect_registryDictionaryFrame typed owned notReverse notParent notLevel notWindow memory effect

theorem sourceSuffixRun_registryDictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after) :
    after.storage.heap layout.children.dictionary = initial.heap layout.children.dictionary ∧
    after.storage.heap layout.intervals = initial.heap layout.intervals := by
  obtain ⟨entries,order,typed⟩ := memory.hierarchy.hierarchy.children.dictionaryTyped
  obtain ⟨clockStorage⟩ := storage.core.clock
  have intervalTyped : initial.heap layout.intervals = some (.dictionary clockStorage.intervalEntries clockStorage.intervalOrder) := by
    have address := Value.reference.inj clockStorage.intervalReference
    simpa only [← address] using clockStorage.intervalHeap
  induction run with
  | refl => exact ⟨rfl,rfl⟩
  | @tail before after previous step ih =>
    obtain ⟨state, stateSlots, actual, currentMemory, targetFrame, phase⟩ := sourceHybridRun_projection memory different parent initialFalse previous
    have history : SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph initial state.storage := by
      simpa [actual] using sourceSuffixRun_sourceHistory storage memory different parent initialFalse previous
    have current := sourceMaintainedHistory_projection storage history
    have currentStep : SourceSuffixStep layout root ⟨state.storage, before.env, before.tree⟩ after := by simpa [actual] using step
    have first : state.storage.heap layout.children.dictionary = initial.heap layout.children.dictionary ∧
        state.storage.heap layout.intervals = initial.heap layout.intervals := by simpa [actual] using ih
    have childFrame := step_dictionaryFrame (first.1.trans typed) currentMemory.hierarchy.hierarchy.children.dictionaryOwned
      (by decide) (by decide) (by decide) (by decide) current currentMemory currentStep
    have intervalOwner := clockEvent_intervalOwner currentMemory.clock.events
    simp only [loopClockLayout] at intervalOwner
    have intervalFrame := step_dictionaryFrame (first.2.trans intervalTyped) intervalOwner
      (by decide) (by decide) (by decide) (by decide) current currentMemory currentStep
    exact ⟨childFrame.trans first.1,intervalFrame.trans first.2⟩

theorem sourceLiteralBodyRun_registryDictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage initial layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (parent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceLiteralBodyStep layout root) ⟨initial, env, tree⟩ after) :
    after.storage.heap layout.children.dictionary = initial.heap layout.children.dictionary ∧
    after.storage.heap layout.intervals = initial.heap layout.intervals :=
  sourceSuffixRun_registryDictionaryFrame storage memory different parent initialFalse
    (sourceLiteralBodyRun_phases memory different parent initialFalse run)

private theorem stackStart_ownedFrame {before after : OwnedHeap} {env next : Environment}
    {frameAddress stackAddress dictionary : Nat} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners dictionary = some role)
    (run : sourceStackStartStatement before env frameAddress stackAddress = some (after,next)) :
    after.heap dictionary = before.heap dictionary := by
  cases node : env "u" <;> simp [sourceStackStartStatement,node] at run
  rename_i value
  cases frame : allocateOwned before frameAddress privateFrameRole
      (.attributes (sourcePendingEntries value) ["u", "children", "idx", "in_graph_search"]) <;> simp [frame] at run
  rename_i framed
  cases stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) <;> simp [stack] at run
  obtain ⟨rfl,_⟩ := run
  have first := allocateOwned_old_frame live owned frame
  exact (allocateOwned_old_frame (allocateOwned_live live frame) (first.2.trans owned) stack).1.trans first.1

theorem sourceLiteralHybridCall_registryDictionaryFrame [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N}
    {before after : SourceTreeEnvironment N} {clock : HybridClock N}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) :
    after.storage.heap layout.children.dictionary = before.storage.heap layout.children.dictionary ∧
    after.storage.heap layout.intervals = before.storage.heap layout.intervals := by
  cases run with
  | call stack body exit =>
    have childFirst := stackStart_ownedFrame memory.live memory.hierarchy.hierarchy.children.dictionaryOwned stack
    have intervalOwner := clockEvent_intervalOwner memory.clock.events
    simp only [loopClockLayout] at intervalOwner
    have intervalFirst := stackStart_ownedFrame memory.live intervalOwner stack
    have current := maintainedHistory_projection storage (sourceStackStart_maintainedHistory stack)
    have stackMemory := sourceCallee_stack_projection memory stack
    obtain ⟨childBody,intervalBody⟩ := sourceLiteralBodyRun_registryDictionaryFrame current stackMemory different parent initialFalse body
    exact ⟨childBody.trans childFirst,intervalBody.trans intervalFirst⟩

variable {V : Type u}
theorem sourceInsertionLiteral_registryDictionaryFrame [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {pred : Nat} {before : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceOuterReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    after.storage.heap layout.children.dictionary = before.heap layout.children.dictionary ∧
    after.storage.heap layout.intervals = before.heap layout.intervals := by
  have initial := callerGraphStorage_successors storage
  have joint := maintainedStorage_currentJoint initial rfl graphReads
  have memory := jointBackendStorage_outerMemory joint reads
  cases run with
  | returned visit guard =>
    have frame := sourceVisitedStart_existingObjects visit
    obtain ⟨entries,order,typed⟩ := memory.hierarchy.hierarchy.children.dictionaryTyped
    obtain ⟨clockStorage⟩ := memory.events.storage
    have address := Value.reference.inj clockStorage.intervalReference
    have intervalTyped : before.heap layout.intervals = some (.dictionary clockStorage.intervalEntries clockStorage.intervalOrder) := by
      simpa only [← address,loopClockLayout] using clockStorage.intervalHeap
    exact ⟨frame _ _ typed,frame _ _ intervalTyped⟩
  | active startup call =>
    have first := sourceOuterStart_registryDictionaryFrame storage graphReads reads startup
    have starts := sourceOuterStart_maintainedHistory initial startup
    obtain ⟨startNode,callee,different,parent,initialFalse,forward,notOld⟩ :=
      sourceOuterStart_jungle_projection memory parents pre post startup
    obtain ⟨childFrame,intervalFrame⟩ := sourceLiteralHybridCall_registryDictionaryFrame
      (maintainedHistory_projection initial starts) callee different parent initialFalse call
    exact ⟨childFrame.trans first.1,intervalFrame.trans first.2⟩
end LNF.Reducible.DfsD3
