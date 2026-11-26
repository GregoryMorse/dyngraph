module

public import LNF.Reducible.SourceDeletionFrameNodeStack

public section

/-! Every actual finite body/while/callee phase retains integer u values and
    source-derived cursor owners. Exhaustion is a control result, not total
    termination/existence. Semantic node-layout membership remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionBody_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph pred ci vc visited stack : Nat}
    {source target time : Int} {frames : List Nat} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames)
    (run : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after) :
    DeletionFrameNodeMemory after (deletionResultFrames result) := by
  cases run with
  | @yield frame rest entered pending advanced finalState node child nextTime cursor newFrame length frameList lengthRead positive header nodeRead entry childReturn iterator next candidate =>
    have member : frame ∈ frames := by simp [frameList]
    have first := sourceDeletionEntry_nodeMemory storage memory member entry
    have firstEffect := sourceDeletionEntry_effect storage (memory.cursors.owned frame member) entry
    have firstStorage := deletionEffect_storage storage firstEffect
    have second := sourceDeletionPending_nodeMemory firstStorage first member childReturn
    have secondEffect := sourceDeletionPending_effect firstStorage (first.cursors.owned frame member) childReturn
    have secondStorage := deletionEffect_storage firstStorage secondEffect
    have nextHistory := sourceDeletionNext_history (tree := tree) (children := children) (graph := graph) next
    have third := deletionFrameNodeMemory_primitives secondStorage second nextHistory
    exact sourceDeletionCandidate_nodeMemory (maintainedHistory_projection secondStorage nextHistory) third member candidate
  | @exhausted frame rest entered pending advanced finalState node nextTime cursor result length frameList lengthRead positive header nodeRead entry childReturn iterator next finish =>
    have member : frame ∈ frames := by simp [frameList]
    have first := sourceDeletionEntry_nodeMemory storage memory member entry
    have firstEffect := sourceDeletionEntry_effect storage (memory.cursors.owned frame member) entry
    have firstStorage := deletionEffect_storage storage firstEffect
    have second := sourceDeletionPending_nodeMemory firstStorage first member childReturn
    have secondEffect := sourceDeletionPending_effect firstStorage (first.cursors.owned frame member) childReturn
    have secondStorage := deletionEffect_storage firstStorage secondEffect
    have nextHistory := sourceDeletionNext_history (tree := tree) (children := children) (graph := graph) next
    have third := deletionFrameNodeMemory_primitives secondStorage second nextHistory
    exact sourceDeletionFinish_nodeMemory (maintainedHistory_projection secondStorage nextHistory) (by simpa [frameList] using third) finish

theorem sourceDeletionWhile_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph pred ci vc visited stack : Nat}
    {source target time finalTime : Int} {frames : List Nat} {fallbackTrigger fallbackRoot trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames)
    (run : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
      frames time before finalTime trigger root after) : DeletionFrameNodeMemory after [] := by
  induction run with
  | empty => exact memory
  | resume body tail ih =>
    have first := sourceDeletionBody_nodeMemory storage memory body
    have effect := (sourceDeletionBody_effect storage memory.cursors.owned body).1
    exact ih (deletionEffect_storage storage effect) first
  | returned body => exact sourceDeletionBody_nodeMemory storage memory body

theorem sourceDeletionHybrid_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph pred ci vc visited : Nat}
    {source target node time finalTime : Int} {trigger root finalTrigger finalRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
      finalTime finalTrigger finalRoot after) : DeletionFrameNodeMemory after [] := by
  cases run with
  | call start loop =>
    exact sourceDeletionWhile_nodeMemory (maintainedHistory_projection storage (sourceDeletionInitialStack_history start))
      (sourceDeletionInitialStack_nodeMemory storage start) loop

end LNF.Reducible.DfsD3
