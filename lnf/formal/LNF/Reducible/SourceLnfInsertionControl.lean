module

public import LNF.Reducible.SourceJointCallerUpdateHistory

public section

/-! Literal insertion readonly guards and the SINGLE accept/reject funnels.
    Preserve Python and/or precedence and repeated current reads. Return
    None, probe booleans and explicit logical ValueError remain distinct.
    Native implicit exceptions/interpreter correspondence stays qualified. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfInsertionForward (heap : Heap) (capture : SourceLnfClosureCapture) (x y : Int) : Option Bool := do
  let parent ← sourceTreeParentRead heap (.reference capture.tree) (.integer y)
  if parent = .integer x then return false
  sourceCallerAncestor heap capture.overlay.intervals x y

@[expose] def sourceLnfInsertionCross (heap : Heap) (intervals : Nat) (x y : Int) : Option Bool := do
  let back ← sourceCallerBackCross heap intervals x y
  if back then return true
  sourceCallerForwardCross heap intervals x y

@[expose] def sourceLnfInsertionRejectGuard (heap : Heap) (capture : SourceLnfClosureCapture) (x y : Int) : Option Bool := do
  let forward ← sourceLnfInsertionForward heap capture x y
  let outer ← if forward then some true else sourceLnfInsertionCross heap capture.overlay.intervals x y
  if !outer then return false
  let header ← sourceLnfIntSubscript heap capture.overlay.headers y
  if header = 0 then return false
  let repeated ← sourceLnfIntSubscript heap capture.overlay.headers y
  let ancestor ← sourceCallerAncestor heap capture.overlay.intervals repeated x
  return !ancestor

@[expose] def sourceLnfInsertionTrivialGuard (heap : Heap) (capture : SourceLnfClosureCapture) (x y : Int) : Option Bool := do
  let forward ← sourceLnfInsertionForward heap capture x y
  if forward then return true
  let cross ← sourceLnfInsertionCross heap capture.overlay.intervals x y
  if !cross then return false
  let header ← sourceLnfIntSubscript heap capture.overlay.headers y
  return header = 0

@[expose] def sourceLnfInsertionExtendGuard (heap : Heap) (capture : SourceLnfClosureCapture) (x y : Int) : Option Bool := do
  let parent ← sourceTreeParentRead heap (.reference capture.tree) (.integer y)
  if parent = .integer x then return false
  let header ← sourceLnfIntSubscript heap capture.overlay.headers y
  return header ≠ 0

inductive SourceLnfInsertionDecision where
  | self
  | accept (demotes : Nat)
  | reject

inductive SourceLnfInsertionOutcome where
  | returnedNone
  | returnedBool (value : Bool)
  | irreducibleError

inductive SourceLnfInsertionSelfApplyRun (layout : SourceLnfStateLayout) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | unchanged {kind : Value}
      (read : readSubscript before.heap (.reference layout.types) (.integer node) = some kind)
      (notNonheader : kind ≠ .integer 0) : SourceLnfInsertionSelfApplyRun layout node before before
  | promote {typed : Heap} {after : OwnedHeap}
      (read : readSubscript before.heap (.reference layout.types) (.integer node) = some (.integer 0))
      (write : dictionaryWrite before.heap (.reference layout.types) node (.integer 3) = some typed)
      (count : SourceLnfCountAdjustRun layout.counts 0 1 ⟨typed,before.owners⟩ after) : SourceLnfInsertionSelfApplyRun layout node before after

theorem sourceLnfInsertionSelfApplyRun_history {before after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    (run : SourceLnfInsertionSelfApplyRun layout node before after) : SourceLnfMaintainedWriteHistory layout before after := by
  cases run with
  | unchanged => exact .done _
  | promote read write count => exact .step (.kind write) (sourceLnfCountAdjustRun_history count)

inductive SourceLnfInsertionFinishRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout) (node : Int) :
    Bool → SourceLnfInsertionDecision → OwnedHeap → OwnedHeap → SourceLnfInsertionOutcome → Prop where
  | selfProbe (state : OwnedHeap) : SourceLnfInsertionFinishRun capture layout node false .self state state (.returnedBool true)
  | selfApply {before after : OwnedHeap} (run : SourceLnfInsertionSelfApplyRun layout node before after) :
      SourceLnfInsertionFinishRun capture layout node true .self before after .returnedNone
  | acceptProbe (demotes : Nat) (state : OwnedHeap) :
      SourceLnfInsertionFinishRun capture layout node false (.accept demotes) state state (.returnedBool true)
  | acceptApply {demotes : Nat} {before after : OwnedHeap}
      (run : SourceLnfCommitOverlayRun capture.overlay layout demotes capture.pred before after) :
      SourceLnfInsertionFinishRun capture layout node true (.accept demotes) before after .returnedNone
  | rejectProbe (state : OwnedHeap) : SourceLnfInsertionFinishRun capture layout node false .reject state state (.returnedBool false)
  | rejectError (state : OwnedHeap) : SourceLnfInsertionFinishRun capture layout node true .reject state state .irreducibleError

theorem sourceLnfInsertionFinishRun_result {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {node : Int} {mode : Bool} {decision : SourceLnfInsertionDecision} {outcome : SourceLnfInsertionOutcome} {children reverse succ : Nat}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (memory : SourceLnfStateMemory before layout)
    (run : SourceLnfInsertionFinishRun capture layout node mode decision before after outcome) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfOutsideFrame before after := by
  cases run with
  | selfProbe => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | selfApply run => exact sourceLnfMaintainedWriteHistory_result storage memory (sourceLnfInsertionSelfApplyRun_history run)
  | acceptProbe => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | acceptApply run => exact sourceLnfCommitOverlayRun_result storage memory run
  | rejectProbe => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | rejectError => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩

theorem sourceLnfInsertionFinishRun_probe {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {node : Int} {mode : Bool} {decision : SourceLnfInsertionDecision} {outcome : SourceLnfInsertionOutcome}
    (run : SourceLnfInsertionFinishRun capture layout node mode decision before after outcome) (probe : mode = false) :
    after = before ∧ ∃ flag, outcome = .returnedBool flag := by
  cases run with
  | selfProbe => exact ⟨rfl,true,rfl⟩
  | acceptProbe => exact ⟨rfl,true,rfl⟩
  | rejectProbe => exact ⟨rfl,false,rfl⟩
  | selfApply => cases probe
  | acceptApply => cases probe
  | rejectError => cases probe

theorem sourceLnfInsertionFinishRun_error {before after : OwnedHeap} {layout : SourceLnfStateLayout} {capture : SourceLnfClosureCapture}
    {node : Int} {mode : Bool} {decision : SourceLnfInsertionDecision} {outcome : SourceLnfInsertionOutcome}
    (run : SourceLnfInsertionFinishRun capture layout node mode decision before after outcome) (error : outcome = .irreducibleError) :
    mode = true ∧ decision = .reject ∧ after = before := by
  cases run with
  | rejectError => exact ⟨rfl,rfl,rfl⟩
  | selfProbe => cases error
  | selfApply => cases error
  | acceptProbe => cases error
  | acceptApply => cases error
  | rejectProbe => cases error

end LNF.Reducible.DfsD3
