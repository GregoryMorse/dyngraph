module

public import LNF.Reducible.SourceLnfDeletionPredScan

public section

/-! Literal drain and final worklist bodies, preserving source chronology:
    pop, maintained header write, optional body/remaining-work updates, CURRENT
    predecessor read/iteration and actual mutable cached predecessor scan. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfDeletionNodeRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache work seeds body : Nat) (head newHead : Int) : Bool → OwnedHeap → OwnedHeap → Prop where
  | final {node : Int} {receiver : Value} {nodes : List Int} {before popped after : OwnedHeap} {written : Heap}
      (pop : SourceLnfSetPopRun work before node popped)
      (write : dictionaryWrite popped.heap (.reference layout.headers) node (.integer newHead) = some written)
      (read : readSubscript written (.reference capture.pred) (.integer node) = some receiver)
      (enumerate : deletionSetInts written receiver = some nodes)
      (scan : SourceLnfDeletionPredScanRun capture layout cache work body head newHead node false nodes ⟨written,popped.owners⟩ after) :
      SourceLnfDeletionNodeRun capture layout cache work seeds body head newHead false before after
  | drain {node : Int} {receiver : Value} {nodes : List Int} {before popped removed after : OwnedHeap} {written added : Heap}
      (pop : SourceLnfSetPopRun seeds before node popped)
      (write : dictionaryWrite popped.heap (.reference layout.headers) node (.integer newHead) = some written)
      (addBody : SourceNativeGraphSetRun .add written (.reference body) node added)
      (removeWork : SourceLnfDeletionMaybeRemoveRun work node ⟨added,popped.owners⟩ removed)
      (read : readSubscript removed.heap (.reference capture.pred) (.integer node) = some receiver)
      (enumerate : deletionSetInts removed.heap receiver = some nodes)
      (scan : SourceLnfDeletionPredScanRun capture layout cache seeds body head newHead node true nodes removed after) :
      SourceLnfDeletionNodeRun capture layout cache work seeds body head newHead true before after

theorem sourceLnfDeletionNodeRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work seeds body : Nat} {head newHead : Int} {main : Bool}
    (run : SourceLnfDeletionNodeRun capture layout cache work seeds body head newHead main before after) : SourceLnfEffectHistory before after := by
  cases run with
  | final pop write read enumerate scan =>
    exact sourceLnfEffectHistory_trans (sourceLnfSetPop_effectHistory pop) (.dictionary write (sourceLnfDeletionPredScanRun_effects scan))
  | drain pop write addBody removeWork read enumerate scan =>
    exact sourceLnfEffectHistory_trans (sourceLnfSetPop_effectHistory pop) (.dictionary write
      (sourceLnfEffectHistory_trans (sourceLnfNativeSet_effectHistory addBody)
        (sourceLnfEffectHistory_trans (sourceLnfDeletionMaybeRemoveRun_effects removeWork) (sourceLnfDeletionPredScanRun_effects scan))))

theorem sourceLnfDeletionNodeRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work seeds body children reverse succ : Nat} {head newHead : Int} {main : Bool}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70)) (workOwned : before.owners work = some (.privateStorage 72))
    (seedsOwned : before.owners seeds = some (.privateStorage 73)) (bodyOwned : before.owners body = some (.privateStorage 75))
    (run : SourceLnfDeletionNodeRun capture layout cache work seeds body head newHead main before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | final pop write read enumerate scan =>
    cases pop with
    | pop remove =>
      have first := sourceLnfDeletionPrivate_set storage memory workOwned (by decide) remove
      have second := sourceLnfMaintainedWriteRun_result first.1 first.2.1 (.header write)
      have third := sourceLnfDeletionPredScanRun_result second.1 second.2.1 cacheOwned workOwned (Or.inl rfl) scan
      exact ⟨third.1,third.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans (sourceLnfOutsideFrame_deletion second.2.2) third.2.2)⟩
  | drain pop write addBody removeWork read enumerate scan =>
    cases pop with
    | pop remove =>
      have first := sourceLnfDeletionPrivate_set storage memory seedsOwned (by decide) remove
      have second := sourceLnfMaintainedWriteRun_result first.1 first.2.1 (.header write)
      have third := sourceLnfDeletionPrivate_set second.1 second.2.1 bodyOwned (by decide) addBody
      have fourth := sourceLnfDeletionMaybeRemoveRun_result third.1 third.2.1 workOwned removeWork
      have owners := sourceLnfEffectHistory_oldOwners third.1.core.live (sourceLnfDeletionMaybeRemoveRun_effects removeWork)
      have fifth := sourceLnfDeletionPredScanRun_result fourth.1 fourth.2.1 (owners _ _ cacheOwned) (owners _ _ seedsOwned) (Or.inr rfl) scan
      exact ⟨fifth.1,fifth.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans (sourceLnfOutsideFrame_deletion second.2.2)
        (sourceLnfDeletionFrame_trans third.2.2 (sourceLnfDeletionFrame_trans fourth.2.2 fifth.2.2)))⟩

inductive SourceLnfDeletionWorkLoopRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache work seeds body : Nat) (head newHead : Int) (main : Bool) : OwnedHeap → OwnedHeap → Prop where
  | done {state : OwnedHeap} (empty : deletionSetLength state.heap (if main then seeds else work) = some 0) :
      SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead main state state
  | step {before middle after : OwnedHeap} {length : Nat}
      (size : deletionSetLength before.heap (if main then seeds else work) = some length) (positive : 0 < length)
      (node : SourceLnfDeletionNodeRun capture layout cache work seeds body head newHead main before middle)
      (tail : SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead main middle after) :
      SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead main before after

theorem sourceLnfDeletionWorkLoopRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work seeds body : Nat} {head newHead : Int} {main : Bool}
    (run : SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead main before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step size positive node tail ih => exact sourceLnfEffectHistory_trans (sourceLnfDeletionNodeRun_effects node) ih

theorem sourceLnfDeletionWorkLoopRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work seeds body children reverse succ : Nat} {head newHead : Int} {main : Bool}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70)) (workOwned : before.owners work = some (.privateStorage 72))
    (seedsOwned : before.owners seeds = some (.privateStorage 73)) (bodyOwned : before.owners body = some (.privateStorage 75))
    (run : SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead main before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  induction run with
  | done => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | step size positive node tail ih =>
    have first := sourceLnfDeletionNodeRun_result storage memory cacheOwned workOwned seedsOwned bodyOwned node
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionNodeRun_effects node)
    have second := ih first.1 first.2.1 (owners _ _ cacheOwned) (owners _ _ workOwned) (owners _ _ seedsOwned) (owners _ _ bodyOwned)
    exact ⟨second.1,second.2.1,sourceLnfDeletionFrame_trans first.2.2 second.2.2⟩

end LNF.Reducible.DfsD3
