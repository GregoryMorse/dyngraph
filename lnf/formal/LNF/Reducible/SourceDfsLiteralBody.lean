module

public import LNF.Reducible.SourceDfsEntryObservations

public section

/-! Literal initialized tail has NO extra header/while/pending tests. Its raw
    actual operations embed into phases only after those pure observations are
    derived from preceding source writes. Every normal body branch is retained. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

inductive SourceLiteralTailRun [DecidableEq N] (layout : SourceLoopLayout N) (root : N)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : OwnedHeap → Environment → HybridTree N → Prop where
  | finish {next : Environment} {timestamp heap : Heap}
      (finished : sourceFrameFinished before.heap env = some true)
      (exit : sourceExitTimestamp before.heap env = some (timestamp, next))
      (pop : sourcePopStatement timestamp next = some heap) :
      SourceLiteralTailRun layout root before env tree ⟨heap, before.owners⟩ next tree
  | skip {next : Environment} {heap : Heap}
      (finished : sourceFrameFinished before.heap env = some false)
      (select : sourceSelectAndAdvance before.heap env = some (heap, next))
      (excluded : sourceCandidateFilter heap next = some false) :
      SourceLiteralTailRun layout root before env tree ⟨heap, before.owners⟩ next tree
  | treePush {next : Environment} {heap : Heap} {address : Nat} {after : OwnedHeap}
      (finished : sourceFrameFinished before.heap env = some false)
      (select : sourceSelectAndAdvance before.heap env = some (heap, next))
      (mode : sourceFrameMode heap next = some false)
      (allowed : sourceCandidateFilter heap next = some true)
      (push : sourcePushStatement ⟨heap, before.owners⟩ next address = some after) :
      SourceLiteralTailRun layout root before env tree after next tree
  | graphPush {next : Environment} {selected reparented widened : Heap} {address : Nat} {after : OwnedHeap}
      {node child oldParent : N}
      (finished : sourceFrameFinished before.heap env = some false)
      (select : sourceSelectAndAdvance before.heap env = some (selected, next))
      (mode : sourceFrameMode selected next = some true)
      (allowed : sourceCandidateFilter selected next = some true)
      (reparent : SourceEncodedReparentRun layout root node child oldParent selected next reparented)
      (widen : sourceWidenStatement reparented next = some widened)
      (push : sourcePushStatement ⟨widened, before.owners⟩ next address = some after) :
      SourceLiteralTailRun layout root before env tree after next (reparentedHierarchy tree root oldParent node child)

theorem sourceLiteralTail_effect [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : OwnedHeap} {env head next : Environment} {tree result : HybridTree N}
    (continues : sourceLoopContinues before.heap env = some true)
    (header : sourceLoopHeader before.heap env = some head) (pending : sourceFramePending before.heap head = some false)
    (run : SourceLiteralTailRun layout root before head tree after next result) :
    SourceInitializedEffectRun layout root before env tree after next result := by
  cases run with
  | finish finished exit pop => exact .finish continues header pending finished exit pop
  | skip finished select excluded => exact .skip continues header pending finished select excluded
  | treePush finished select mode allowed push => exact .treePush continues header pending finished select mode allowed push
  | graphPush finished select mode allowed reparent widen push => exact .graphPush continues header pending finished select mode allowed reparent widen push

theorem sourceInitializedEffect_literalTail [DecidableEq N] {layout : SourceLoopLayout N} {root : N}
    {before after : OwnedHeap} {env next : Environment} {tree result : HybridTree N}
    (run : SourceInitializedEffectRun layout root before env tree after next result) :
    ∃ head, sourceLoopContinues before.heap env = some true ∧ sourceLoopHeader before.heap env = some head ∧
      sourceFramePending before.heap head = some false ∧ SourceLiteralTailRun layout root before head tree after next result := by
  cases run with
  | finish continues header pending finished exit pop => exact ⟨_, continues, header, pending, .finish finished exit pop⟩
  | skip continues header pending finished select excluded => exact ⟨_, continues, header, pending, .skip finished select excluded⟩
  | treePush continues header pending finished select mode allowed push => exact ⟨_, continues, header, pending, .treePush finished select mode allowed push⟩
  | graphPush continues header pending finished select mode allowed reparent widen push =>
    exact ⟨_, continues, header, pending, .graphPush finished select mode allowed reparent widen push⟩

inductive SourceLiteralRootPrefix [DecidableEq N] (layout : SourceLoopLayout N) (root : N)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : Prop where
  | rootBranch {head next : Environment} {node : N} {started cleared : OwnedHeap} {result : HybridTree N} {address : Nat}
      (header : sourceLoopHeader before.heap env = some head)
      (nodeRead : head "u" = some (.integer (layout.children.label node)))
      (pending : sourceFramePending before.heap head = some true)
      (start : SourceEntryStartRun before head true started next)
      (capture : ChildIteratorCapture started.heap (.reference layout.children.tree) (layout.children.label node) address)
      (clear : HeapMutableClearRun layout.children root node address 0 started tree cleared result)
      (comparison : graphSnapshotNonRoot cleared.heap (.reference layout.children.tree)
        (.integer (layout.children.label node)) = some false) : SourceLiteralRootPrefix layout root before env tree

theorem sourceLiteralRootPrefix_impossible [DecidableEq N] {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : HeapHybridState N} {env : Environment} {tree : HybridTree N}
    {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (targetParent : tree.parent target = some source)
    (run : SourceLiteralRootPrefix layout root before.storage env tree) : False := by
  cases run with
  | rootBranch header nodeRead pending start capture clear comparison =>
    cases slots with
    | nil =>
      simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, actualNode⟩ := sourceLoopHeader_projection memory header
      have nodeEq := layout.children.label_injective (Value.integer.inj (Option.some.inj (nodeRead.symm.trans actualNode)))
      subst_vars
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead actualNode start
      have nonRoot := ancestor_true_notRoot tree.parent root target top.frame.node memory.hierarchy.rootNil
        (graphHierarchy_target_notRoot memory.hierarchy targetParent) guard
      have rootRead := (heapMutableClear_attributeFrame clear "virtual_root").trans startedMemory.rootRead
      have labelDifferent : layout.children.label top.frame.node ≠ layout.children.label root :=
        fun equal => nonRoot (layout.children.label_injective equal)
      simp [graphSnapshotNonRoot, rootRead, compareValues, labelDifferent] at comparison

inductive SourceLiteralBodyStep [DecidableEq N] (layout : SourceLoopLayout N) (root : N) :
    SourceTreeEnvironment N → SourceTreeEnvironment N → Prop where
  | initialized {before after : SourceTreeEnvironment N} {head : Environment}
      (continues : sourceLoopContinues before.storage.heap before.env = some true)
      (header : sourceLoopHeader before.storage.heap before.env = some head)
      (pending : sourceFramePending before.storage.heap head = some false)
      (tail : SourceLiteralTailRun layout root before.storage head before.tree after.storage after.env after.tree) :
      SourceLiteralBodyStep layout root before after
  | pending {before middle after : SourceTreeEnvironment N} {head : Environment} {node : N}
      (header : sourceLoopHeader before.storage.heap before.env = some head)
      (nodeRead : head "u" = some (.integer (layout.children.label node)))
      (entry : SourcePendingEntryRun layout root node before.storage before.env before.tree middle.storage middle.env middle.tree)
      (tail : SourceLiteralTailRun layout root middle.storage middle.env middle.tree after.storage after.env after.tree) :
      SourceLiteralBodyStep layout root before after
  | rootBranch {before after : SourceTreeEnvironment N}
      (prefixRun : SourceLiteralRootPrefix layout root before.storage before.env before.tree) :
      SourceLiteralBodyStep layout root before after

theorem sourceLiteralBodyStep_phases [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {before after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (previous : Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ before)
    (run : SourceLiteralBodyStep layout root before after) :
    Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after := by
  cases run with
  | initialized continues header pending tail =>
    exact .tail previous (.initialized (sourceLiteralTail_effect continues header pending tail))
  | @pending middle _ head node header nodeRead entry tail =>
    obtain ⟨state, stateSlots, storage, currentMemory, frame, phase⟩ :=
      sourceHybridRun_projection memory different targetParent initialFalse previous
    have parent : before.tree.parent target = some source := frame.1.trans targetParent
    have headerCurrent : sourceLoopHeader state.storage.heap before.env = some head := by simpa [storage] using header
    cases stateSlots with
    | nil =>
      simp [sourceLoopHeader, currentMemory.bindings.stack, bindHybridTop, arrayLastRead,
        currentMemory.privateState.stack.array, privateStackValues] at headerCurrent
    | cons top rest =>
      obtain ⟨headMemory, frameRead, currentNode⟩ := sourceLoopHeader_projection currentMemory headerCurrent
      have nodeEq : node = top.frame.node := layout.children.label_injective
        (Value.integer.inj (Option.some.inj (nodeRead.symm.trans currentNode)))
      subst node
      have actualPending : sourceFramePending state.storage.heap head = some true := by
        have onBefore : sourceFramePending before.storage.heap head = some true := by
          obtain ⟨actualHead, actualHeader, pending⟩ := sourcePendingEntry_pending entry
          have headEq := Option.some.inj (actualHeader.symm.trans header)
          simpa [← headEq] using pending
        simpa [storage] using onBefore
      have pendingNone := sourceFramePending_true (headMemory.privateState.stack.frames top (by simp)) frameRead actualPending
      have topEq : state.control.stack = top.frame :: rest.map (fun slot => slot.frame) := by simpa using currentMemory.privateState.frames.symm
      have graphSafe : TreeAncestorRun before.tree.parent target (some top.frame.node) true → top.frame.node ≠ source := by
        intro guard
        rcases phase with prefixCase | protectedControl
        · rcases prefixCase with ⟨treeEq, logical⟩
          have consistent : ∀ node child, child ∈ before.tree.children node → before.tree.parent child = some node :=
            fun node child member => currentMemory.hierarchy.consistent node child
              ((encodeNodes_member layout.children.label layout.children.label_injective child (before.tree.children node)).mpr member)
          have firstFalse : TreeAncestorRun before.tree.parent target (some startNode) false := by simpa [treeEq] using initialFalse
          rw [← treeEq] at logical
          obtain ⟨atTarget, _, _, _⟩ := hybridPrefix_firstGraph_target before.tree source target startNode
            consistent parent firstFalse clock state.control logical top.frame (rest.map (fun slot => slot.frame)) topEq guard
          rw [atTarget]
          exact different
        · exact graphControl_pending_notSource protectedControl top.frame (by simp [topEq]) pendingNone
      have entryCurrent : SourcePendingEntryRun layout root top.frame.node state.storage before.env before.tree
          middle.storage middle.env middle.tree := by simpa [storage] using entry
      obtain ⟨continues, sameHeader, initialized⟩ := sourcePendingEntry_pureObservations currentMemory parent graphSafe entryCurrent
      exact .tail (.tail previous (.enter header nodeRead entry))
        (.initialized (sourceLiteralTail_effect continues sameHeader initialized tail))
  | rootBranch prefixRun =>
    obtain ⟨state, stateSlots, storage, currentMemory, frame, phase⟩ :=
      sourceHybridRun_projection memory different targetParent initialFalse previous
    have currentRoot : SourceLiteralRootPrefix layout root state.storage before.env before.tree := by simpa [storage] using prefixRun
    exact False.elim (sourceLiteralRootPrefix_impossible currentMemory (frame.1.trans targetParent) currentRoot)

theorem sourceLiteralBodyRun_phases [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {clock : HybridClock N}
    {initial : OwnedHeap} {env : Environment} {tree : HybridTree N} {after : SourceTreeEnvironment N}
    {slots : List (PrivateFrameSlot N)}
    (memory : SourceLoopMemory layout root target successors (heapHybridInitial initial startNode clock) env tree slots)
    (different : target ≠ source) (targetParent : tree.parent target = some source)
    (initialFalse : TreeAncestorRun tree.parent target (some startNode) false)
    (run : Reach (SourceLiteralBodyStep layout root) ⟨initial, env, tree⟩ after) :
    Reach (SourceSuffixStep layout root) ⟨initial, env, tree⟩ after := by
  induction run with
  | refl => exact .refl
  | tail previous step ih => exact sourceLiteralBodyStep_phases memory different targetParent initialFalse ih step

end LNF.Reducible.DfsD3
