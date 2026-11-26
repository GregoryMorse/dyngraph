module

public import LNF.Reducible.SourceDeletionFrameNodeEntry

public section

/-! Actual pushes and BOTH candidate modes create integer-u frames and retain
    existing u values/cursor owners. Ghost frame list follows SAME source run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionPush_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph stack frame : Nat} {node : Int}
    {trigger root : Option Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames)
    (run : SourceDeletionPushRun stack node trigger root before frame after) : DeletionFrameNodeMemory after (frame :: frames) := by
  have full := run
  cases run with
  | push allocate append =>
    have old := deletionFrameNodeMemory_primitives storage memory (sourceDeletionPush_history full)
    have new := deletionFrameNodeMemory_primitives (maintainedStorage_allocate storage allocate)
      (deletionFrameAllocation_nodeMemory allocate) (.array (arrayAppend_mutation _ _ _ _ append) (.done _))
    exact deletionFrameNodeMemory_cons new old

theorem sourceDeletionCandidate_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame : Nat}
    {node child : Int} {newFrame : Option Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    DeletionFrameNodeMemory after (newFrame.elim frames (fun address => address :: frames)) := by
  cases run with
  | graphAbsent => exact memory
  | graphVisited => exact memory
  | treeSkip => exact memory
  | graphPush mode memberRead visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    have first := sourceTreeRemoveEdge_history storage remove
    have firstStorage := maintainedHistory_projection storage first
    have second := sourceTreeAddEdge_history firstStorage add
    have secondStorage := maintainedHistory_projection firstStorage second
    have secondNodes := deletionFrameNodeMemory_primitives storage memory (maintainedBackendHistory_trans first second)
    have third := deletionFrameNodeMemory_noniterWrite secondNodes (by decide) (by decide) storePending
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (secondNodes.cursors.owned frame member) storePending
    exact sourceDeletionPush_nodeMemory (deletionEffect_storage secondStorage effect) third push
  | treePush mode included storePending triggerRead rootRead push =>
    have first := deletionFrameNodeMemory_noniterWrite memory (by decide) (by decide) storePending
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (memory.cursors.owned frame member) storePending
    exact sourceDeletionPush_nodeMemory (deletionEffect_storage storage effect) first push

theorem sourceDeletionFinish_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph ci stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    DeletionFrameNodeMemory after (deletionResultFrames result) := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have first := sourceDeletionExitClock_primitives storage clock
    have firstStorage := maintainedHistory_projection storage first
    have firstNodes := deletionFrameNodeMemory_primitives storage memory first
    have second := deletionFrameNodeMemory_primitives firstStorage firstNodes (.array (rebuildArrayPop_mutation pop) (.done _))
    exact deletionFrameNodeMemory_subset second (by intro address member; cases member)
  | @parent clocked popped triggered rooted afterHeap nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have first := sourceDeletionExitClock_primitives storage clock
    have firstStorage := maintainedHistory_projection storage first
    have firstNodes := deletionFrameNodeMemory_primitives storage memory first
    have second := deletionFrameNodeMemory_primitives firstStorage firstNodes (.array (rebuildArrayPop_mutation pop) (.done _))
    have restNodes := deletionFrameNodeMemory_subset second (rest := rest) (by intro address member; exact List.mem_cons_of_mem frame member)
    have third := deletionFrameNodeMemory_noniterWrite (before := ⟨popped,clocked.owners⟩) restNodes (by decide) (by decide) storeTrigger
    have fourth := deletionFrameNodeMemory_noniterWrite (before := ⟨triggered,clocked.owners⟩) third (by decide) (by decide) storeRoot
    exact deletionFrameNodeMemory_noniterWrite (before := ⟨rooted,clocked.owners⟩) fourth (by decide) (by decide) storeChild

end LNF.Reducible.DfsD3
