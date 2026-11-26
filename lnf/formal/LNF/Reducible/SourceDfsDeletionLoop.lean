module

public import LNF.Reducible.SourceDfsDeletionPush

public section

/-! Complete finite normal delHybridDFS body/control, including StopIteration,
    post/pop/early return and parent trigger/r/pending handoff. Ghost frame
    addresses follow the SAME source pushes/pops; owners derive from startup. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive DeletionStepResult where
  | resume (frames : List Nat) (time : Int)
  | returned (time : Int) (trigger root : Option Int)

@[expose] def deletionResultFrames : DeletionStepResult → List Nat
  | .resume frames _ => frames
  | .returned _ _ _ => []

inductive SourceDeletionFinishRun (intervals reverse ci stack frame : Nat) (rest : List Nat) (node time : Int)
    (before : OwnedHeap) : DeletionStepResult → OwnedHeap → Prop where
  | last {clocked : OwnedHeap} {popped : Heap} {nextTime : Int} {trigger root : Option Int}
      (clock : SourceDeletionExitClockRun intervals reverse ci node time before nextTime clocked)
      (triggerRead : deletionFrameOptional clocked.heap frame "trigger" = some trigger)
      (rootRead : deletionFrameOptional clocked.heap frame "r" = some root)
      (pop : arrayPopLast clocked.heap (.reference stack) = some (.reference frame, popped))
      (empty : deletionArrayLength popped stack = some 0) (restEmpty : rest = []) :
      SourceDeletionFinishRun intervals reverse ci stack frame rest node time before
        (.returned nextTime trigger root) ⟨popped, clocked.owners⟩
  | parent {clocked : OwnedHeap} {popped triggered rooted after : Heap} {nextTime : Int}
      {trigger root : Option Int} {parent : Nat} {others : List Nat} {length : Nat}
      (clock : SourceDeletionExitClockRun intervals reverse ci node time before nextTime clocked)
      (triggerRead : deletionFrameOptional clocked.heap frame "trigger" = some trigger)
      (rootRead : deletionFrameOptional clocked.heap frame "r" = some root)
      (pop : arrayPopLast clocked.heap (.reference stack) = some (.reference frame, popped))
      (nonempty : deletionArrayLength popped stack = some length) (positive : 0 < length)
      (parentRead : arrayLastRead popped (.reference stack) = some (.reference parent))
      (restParents : rest = parent :: others)
      (storeTrigger : stringKeyWrite popped (.reference parent) "trigger" (deletionOptionalValue trigger) = some triggered)
      (storeRoot : stringKeyWrite triggered (.reference parent) "r" (deletionOptionalValue root) = some rooted)
      (storeChild : stringKeyWrite rooted (.reference parent) "pending_child" (.integer node) = some after) :
      SourceDeletionFinishRun intervals reverse ci stack frame rest node time before (.resume rest nextTime) ⟨after, clocked.owners⟩

theorem sourceDeletionFinish_effect {before after : OwnedHeap} {tree children intervals reverse graph ci stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : DeletionFramesOwned before (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    DeletionStorageEffect tree children intervals reverse graph before after ∧ DeletionFramesOwned after (deletionResultFrames result) := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have first := sourceDeletionExitClock_effect storage clock
    have second := deletionEffect_primitives (deletionEffect_storage storage first)
      (.array (rebuildArrayPop_mutation pop) (.done _))
    exact ⟨deletionEffect_trans first second, fun _ member => by simp [deletionResultFrames] at member⟩
  | @parent clocked popped triggered rooted after nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have first := sourceDeletionExitClock_effect storage clock
    have second := deletionEffect_primitives (deletionEffect_storage storage first)
      (.array (rebuildArrayPop_mutation pop) (.done _))
    have start := deletionEffect_trans first second
    have parentOwner := start.2 parent privateFrameRole (owned parent (by simp [restParents]))
    have third := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) parentOwner storeTrigger
    have fourth := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (third.2 _ _ parentOwner) storeRoot
    have fifth := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (fourth.2 _ _ (third.2 _ _ parentOwner)) storeChild
    have effect := deletionEffect_trans start (deletionEffect_trans third (deletionEffect_trans fourth fifth))
    exact ⟨effect, fun address member => effect.2 address _ (owned address (List.mem_cons_of_mem frame member))⟩

inductive SourceDeletionBodyRun (tree children intervals reverse graph pred ci vc visited stack : Nat) (source target : Int)
    (frames : List Nat) (time : Int) (before : OwnedHeap) : DeletionStepResult → OwnedHeap → Prop where
  | yield {frame : Nat} {rest : List Nat} {entered pending : OwnedHeap} {advanced : Heap} {after : OwnedHeap}
      {node child nextTime : Int} {cursor : Value} {newFrame : Option Nat} {length : Nat}
      (frameList : frames = frame :: rest)
      (lengthRead : deletionArrayLength before.heap stack = some length) (positive : 0 < length)
      (header : arrayLastRead before.heap (.reference stack) = some (.reference frame))
      (nodeRead : stringKeyRead before.heap (.reference frame) "u" = some (.integer node))
      (entry : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime entered)
      (childReturn : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target nextTime entered pending)
      (iterator : stringKeyRead pending.heap (.reference frame) "iter" = some cursor)
      (next : SourceDeletionNextRun intervals reverse cursor pending.heap (some child) advanced)
      (candidate : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child
        ⟨advanced, pending.owners⟩ newFrame after) :
      SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before
        (.resume (newFrame.elim frames (fun address => address :: frames)) nextTime) after
  | exhausted {frame : Nat} {rest : List Nat} {entered pending : OwnedHeap} {advanced : Heap} {after : OwnedHeap}
      {node nextTime : Int} {cursor : Value} {result : DeletionStepResult} {length : Nat}
      (frameList : frames = frame :: rest)
      (lengthRead : deletionArrayLength before.heap stack = some length) (positive : 0 < length)
      (header : arrayLastRead before.heap (.reference stack) = some (.reference frame))
      (nodeRead : stringKeyRead before.heap (.reference frame) "u" = some (.integer node))
      (entry : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime entered)
      (childReturn : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target nextTime entered pending)
      (iterator : stringKeyRead pending.heap (.reference frame) "iter" = some cursor)
      (next : SourceDeletionNextRun intervals reverse cursor pending.heap none advanced)
      (finish : SourceDeletionFinishRun intervals reverse ci stack frame rest node nextTime ⟨advanced, pending.owners⟩ result after) :
      SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after

theorem sourceDeletionBody_effect {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time : Int}
    {frames : List Nat} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : DeletionFramesOwned before frames)
    (run : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before result after) :
    DeletionStorageEffect tree children intervals reverse graph before after ∧ DeletionFramesOwned after (deletionResultFrames result) := by
  cases run with
  | @yield frame rest entered pending advanced after node child nextTime cursor newFrame length frameList lengthRead positive header nodeRead entry childReturn iterator next candidate =>
    have frameOwner := owned frame (by simp [frameList])
    have first := sourceDeletionEntry_effect storage frameOwner entry
    have second := sourceDeletionPending_effect (deletionEffect_storage storage first) (first.2 _ _ frameOwner) childReturn
    have start := deletionEffect_trans first second
    have third := deletionEffect_primitives (deletionEffect_storage storage start) (sourceDeletionNext_history next)
    have readEffect := deletionEffect_trans start third
    have fourth := sourceDeletionCandidate_effect (deletionEffect_storage storage readEffect) (readEffect.2 _ _ frameOwner) candidate
    have effect := deletionEffect_trans readEffect fourth
    refine ⟨effect, ?_⟩
    cases newFrame with
    | none => exact deletionEffect_frames owned effect
    | some address =>
      intro location member
      rcases List.mem_cons.mp member with same | previous
      · subst location; exact sourceDeletionCandidate_newOwner candidate rfl
      · exact effect.2 _ _ (owned _ previous)
  | @exhausted frame rest entered pending advanced after node nextTime cursor result length frameList lengthRead positive header nodeRead entry childReturn iterator next finish =>
    have frameOwner := owned frame (by simp [frameList])
    have first := sourceDeletionEntry_effect storage frameOwner entry
    have second := sourceDeletionPending_effect (deletionEffect_storage storage first) (first.2 _ _ frameOwner) childReturn
    have start := deletionEffect_trans first second
    have third := deletionEffect_primitives (deletionEffect_storage storage start) (sourceDeletionNext_history next)
    have readEffect := deletionEffect_trans start third
    have finishOwned := deletionEffect_frames owned readEffect
    rw [frameList] at finishOwned
    have fourth := sourceDeletionFinish_effect (deletionEffect_storage storage readEffect) finishOwned finish
    exact ⟨deletionEffect_trans readEffect fourth.1, fourth.2⟩

inductive SourceDeletionWhileRun (tree children intervals reverse graph pred ci vc visited stack : Nat) (source target : Int)
    (fallbackTrigger fallbackRoot : Option Int) : List Nat → Int → OwnedHeap → Int → Option Int → Option Int → OwnedHeap → Prop where
  | empty {before : OwnedHeap} {time : Int}
      (guardRead : deletionArrayLength before.heap stack = some 0) :
      SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
        [] time before time fallbackTrigger fallbackRoot before
  | resume {before middle after : OwnedHeap} {frames nextFrames : List Nat} {time nextTime finalTime : Int}
      {trigger root : Option Int}
      (body : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before (.resume nextFrames nextTime) middle)
      (tail : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
        nextFrames nextTime middle finalTime trigger root after) :
      SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
        frames time before finalTime trigger root after
  | returned {before after : OwnedHeap} {frames : List Nat} {time finalTime : Int} {trigger root : Option Int}
      (body : SourceDeletionBodyRun tree children intervals reverse graph pred ci vc visited stack source target frames time before (.returned finalTime trigger root) after) :
      SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
        frames time before finalTime trigger root after

theorem sourceDeletionWhile_effect {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited stack : Nat} {source target time finalTime : Int}
    {frames : List Nat} {fallbackTrigger fallbackRoot trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : DeletionFramesOwned before frames)
    (run : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target fallbackTrigger fallbackRoot
      frames time before finalTime trigger root after) : DeletionStorageEffect tree children intervals reverse graph before after := by
  induction run with
  | empty => exact deletionEffect_done _ _ _ _ _ _
  | resume body tail ih =>
    have first := sourceDeletionBody_effect storage owned body
    exact deletionEffect_trans first.1 (ih (deletionEffect_storage storage first.1) first.2)
  | returned body => exact (sourceDeletionBody_effect storage owned body).1

inductive SourceDeletionHybridRun (tree children intervals reverse graph pred ci vc visited : Nat) (source target node time : Int)
    (trigger root : Option Int) (before : OwnedHeap) : Int → Option Int → Option Int → OwnedHeap → Prop where
  | call {started after : OwnedHeap} {frame stack : Nat} {finalTime : Int} {finalTrigger finalRoot : Option Int}
      (start : SourceDeletionInitialStackRun node trigger root before frame stack started)
      (loop : SourceDeletionWhileRun tree children intervals reverse graph pred ci vc visited stack source target trigger root
        [frame] time started finalTime finalTrigger finalRoot after) :
      SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
        finalTime finalTrigger finalRoot after

theorem sourceDeletionHybrid_effect {before after : OwnedHeap}
    {tree children intervals reverse graph pred ci vc visited : Nat} {source target node time finalTime : Int}
    {trigger root finalTrigger finalRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionHybridRun tree children intervals reverse graph pred ci vc visited source target node time trigger root before
      finalTime finalTrigger finalRoot after) : DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | call start loop =>
    have first := deletionEffect_primitives storage (sourceDeletionInitialStack_history start)
    exact deletionEffect_trans first (sourceDeletionWhile_effect (deletionEffect_storage storage first)
      (sourceDeletionInitialStack_frames storage start) loop)

end LNF.Reducible.DfsD3
