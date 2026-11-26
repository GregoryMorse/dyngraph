module

public import LNF.Reducible.SourceDfsSnapshotDeletionEntry

public section

/-! Actual candidate pushes and finish/pop construct next cursor metadata and
    payload frames. All owners derive preceding source allocations/effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem deletionCursorMemory_cons {state : OwnedHeap} {frame : Nat} {frames : List Nat}
    (new : DeletionCursorMemory state [frame]) (old : DeletionCursorMemory state frames) : DeletionCursorMemory state (frame :: frames) := by
  refine ⟨?_, ?_, ?_⟩
  · intro address member
    rcases List.mem_cons.mp member with same | previous
    · subst address; exact new.owned frame (by simp)
    · exact old.owned address previous
  · intro address member
    rcases List.mem_cons.mp member with same | previous
    · subst address; exact new.typed frame (by simp)
    · exact old.typed address previous
  · intro address member cursor read
    rcases List.mem_cons.mp member with same | previous
    · subst address; exact new.iterators frame (by simp) cursor read
    · exact old.iterators address previous cursor read

theorem sourceDeletionPush_protect {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat}
    {node : Int} {trigger root : Option Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwner : before.owners stack = some (.privateStorage 22)) (memory : DeletionCursorMemory before frames)
    (run : SourceDeletionPushRun stack node trigger root before frame after) :
    SnapshotPayloadFrame before after ∧ DeletionCursorMemory after (frame :: frames) := by
  have full := run
  cases run with
  | push allocate append =>
    have first := snapshotPayloadFrame_allocate storage.core.live allocate
    have currentOwner := (allocateOwned_old_frame storage.core.live stackOwner allocate).2.trans stackOwner
    have second := snapshotArrayAppend_frame currentOwner (by simp [SnapshotPayloadRegion]) append
    have old := deletionCursorMemory_primitives storage memory (sourceDeletionPush_history full)
    have new := deletionCursorMemory_primitives (maintainedStorage_allocate storage allocate)
      (deletionFrameAllocation_cursorMemory allocate) (.array (arrayAppend_mutation _ _ _ _ append) (.done _))
    exact ⟨snapshotPayloadFrame_trans first second, deletionCursorMemory_cons new old⟩

theorem sourceDeletionCandidate_protect {before after : OwnedHeap}
    {tree children intervals reverse graph ci vc visited stack frame : Nat} {node child : Int} {newFrame : Option Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (stackOwner : before.owners stack = some (.privateStorage 22)) (memory : DeletionCursorMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    SnapshotPayloadFrame before after ∧ DeletionCursorMemory after (newFrame.elim frames (fun address => address :: frames)) := by
  cases run with
  | graphAbsent => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | graphVisited => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | treeSkip => exact ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, memory⟩
  | graphPush mode memberRead visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    have f1 := sourceTreeRemoveEdge_snapshotFrame storage succField remove
    have h1 := sourceTreeRemoveEdge_history storage remove
    have s1 := maintainedHistory_projection storage h1
    have field1 := sourcePrimitiveHistory_succField storage succField h1
    have f2 := sourceTreeAddEdge_snapshotFrame s1 field1 add
    have h2 := sourceTreeAddEdge_history s1 add
    have s2 := maintainedHistory_projection s1 h2
    have m2 := deletionCursorMemory_primitives storage memory (maintainedBackendHistory_trans h1 h2)
    have third := deletionNoniterWrite_protect m2 member (by decide) storePending
    have h3 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (m2.owned frame member) storePending
    have fourth := sourceDeletionPush_protect (deletionEffect_storage s2 h3) stackOwner third.2 push
    exact ⟨snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans third.1 fourth.1)), fourth.2⟩
  | treePush mode included storePending triggerRead rootRead push =>
    have first := deletionNoniterWrite_protect memory member (by decide) storePending
    have h1 := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) (memory.owned frame member) storePending
    have second := sourceDeletionPush_protect (deletionEffect_storage storage h1) stackOwner first.2 push
    exact ⟨snapshotPayloadFrame_trans first.1 second.1, second.2⟩

theorem sourceDeletionExitClock_primitives {before after : OwnedHeap} {tree children intervals reverse graph ci : Nat} {node time nextTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | skip => exact .done _
  | write guardRead clock lowWrite =>
    exact maintainedBackendHistory_trans (timestampHeapRun_maintainedHistory storage clock)
      (.array (arraySet_mutation lowWrite) (.done _))

theorem sourceDeletionFinish_protect {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    SnapshotPayloadFrame before after ∧ DeletionCursorMemory after (deletionResultFrames result) := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have f1 := sourceDeletionExitClock_snapshotFrame storage privateMemory.ciOwned clock
    have h1 := sourceDeletionExitClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have m1 := deletionCursorMemory_primitives storage memory h1
    have stackOwner := maintainedHistory_oldOwners storage h1 _ _ privateMemory.stackOwned
    have f2 := snapshotArrayPop_frame stackOwner (by simp [SnapshotPayloadRegion]) pop
    have m2 := deletionCursorMemory_primitives s1 m1 (.array (rebuildArrayPop_mutation pop) (.done _))
    exact ⟨snapshotPayloadFrame_trans f1 f2, deletionCursorMemory_subset m2 (by intro address member; cases member)⟩
  | @parent clocked popped triggered rooted finalHeap nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have f1 := sourceDeletionExitClock_snapshotFrame storage privateMemory.ciOwned clock
    have h1 := sourceDeletionExitClock_primitives storage clock
    have s1 := maintainedHistory_projection storage h1
    have m1 := deletionCursorMemory_primitives storage memory h1
    have stackOwner := maintainedHistory_oldOwners storage h1 _ _ privateMemory.stackOwned
    have f2 := snapshotArrayPop_frame stackOwner (by simp [SnapshotPayloadRegion]) pop
    have m2 := deletionCursorMemory_primitives s1 m1 (.array (rebuildArrayPop_mutation pop) (.done _))
    have restMemory : DeletionCursorMemory _ rest := deletionCursorMemory_subset m2 (by intro address member; exact List.mem_cons_of_mem frame member)
    have parentMember : parent ∈ rest := by simp [restParents]
    have third := deletionNoniterWrite_protect restMemory parentMember (by decide) storeTrigger
    have fourth := deletionNoniterWrite_protect third.2 parentMember (by decide) storeRoot
    have fifth := deletionNoniterWrite_protect fourth.2 parentMember (by decide) storeChild
    exact ⟨snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans third.1 (snapshotPayloadFrame_trans fourth.1 fifth.1))), fifth.2⟩

end LNF.Reducible.DfsD3
