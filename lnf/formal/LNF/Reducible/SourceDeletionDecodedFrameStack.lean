module

public import LNF.Reducible.SourceDeletionDecodedFrameEntry

public section

/-! Actual pushes and BOTH candidate modes create semantic-label frames and retain
    existing u values/cursor owners. Ghost frame list follows SAME source run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u} {label : N → Int}

theorem sourceDeletionPush_decodedMemory {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat} {node : N}
    {trigger root : Option Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionDecodedFrameMemory before label frames)
    (run : SourceDeletionPushRun stack (label node) trigger root before frame after) : DeletionDecodedFrameMemory after label (frame :: frames) := by
  have full := run
  cases run with
  | push allocate append =>
    have old := deletionFrameDecodedMemory_primitives storage memory (sourceDeletionPush_history full)
    have new := deletionFrameDecodedMemory_primitives (maintainedStorage_allocate storage allocate)
      (deletionFrameAllocation_decodedMemory allocate) (.array (arrayAppend_mutation _ _ _ _ append) (.done _))
    exact deletionFrameDecodedMemory_cons new old

theorem sourceDeletionCandidate_decodedMemory {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame : Nat}
    {node : Int} {child : N} {newFrame : Option Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionDecodedFrameMemory before label frames) (member : frame ∈ frames)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node (label child) before newFrame after) :
    DeletionDecodedFrameMemory after label (newFrame.elim frames (fun address => address :: frames)) := by
  cases run with
  | graphAbsent => exact memory
  | graphVisited => exact memory
  | treeSkip => exact memory
  | graphPush mode memberRead visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    have first := sourceTreeRemoveEdge_history storage remove
    have firstStorage := maintainedHistory_projection storage first
    have second := sourceTreeAddEdge_history firstStorage add
    have secondStorage := maintainedHistory_projection firstStorage second
    have secondNodes := deletionFrameDecodedMemory_primitives storage memory (maintainedBackendHistory_trans first second)
    have third := deletionFrameDecodedMemory_noniterWrite secondNodes (by decide) (by decide) storePending
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (secondNodes.cursors.owned frame member) storePending
    exact sourceDeletionPush_decodedMemory (deletionEffect_storage secondStorage effect) third push
  | treePush mode included storePending triggerRead rootRead push =>
    have first := deletionFrameDecodedMemory_noniterWrite memory (by decide) (by decide) storePending
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (memory.cursors.owned frame member) storePending
    exact sourceDeletionPush_decodedMemory (deletionEffect_storage storage effect) first push

theorem sourceDeletionFinish_decodedMemory {before after : OwnedHeap} {tree children intervals reverse graph ci stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionDecodedFrameMemory before label (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    DeletionDecodedFrameMemory after label (deletionResultFrames result) := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have first := sourceDeletionExitClock_primitives storage clock
    have firstStorage := maintainedHistory_projection storage first
    have firstNodes := deletionFrameDecodedMemory_primitives storage memory first
    have second := deletionFrameDecodedMemory_primitives firstStorage firstNodes (.array (rebuildArrayPop_mutation pop) (.done _))
    exact deletionFrameDecodedMemory_subset second (by intro address member; cases member)
  | @parent clocked popped triggered rooted afterHeap nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have first := sourceDeletionExitClock_primitives storage clock
    have firstStorage := maintainedHistory_projection storage first
    have firstNodes := deletionFrameDecodedMemory_primitives storage memory first
    have second := deletionFrameDecodedMemory_primitives firstStorage firstNodes (.array (rebuildArrayPop_mutation pop) (.done _))
    have restNodes := deletionFrameDecodedMemory_subset second (rest := rest) (by intro address member; exact List.mem_cons_of_mem frame member)
    have third := deletionFrameDecodedMemory_noniterWrite (before := ⟨popped,clocked.owners⟩) restNodes (by decide) (by decide) storeTrigger
    have fourth := deletionFrameDecodedMemory_noniterWrite (before := ⟨triggered,clocked.owners⟩) third (by decide) (by decide) storeRoot
    exact deletionFrameDecodedMemory_noniterWrite (before := ⟨rooted,clocked.owners⟩) fourth (by decide) (by decide) storeChild

end LNF.Reducible.DfsD3
