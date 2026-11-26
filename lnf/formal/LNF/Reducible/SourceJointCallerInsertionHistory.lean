module

public import LNF.Reducible.SourceLnfInsertionCallback

public section

/-! Repeated actual insertion callbacks and supported prior update chunks.
    Each probe/apply is its OWN source execution: no verdict/effect equality
    or idempotence contract connects two invocations. Remaining whole DFS/
    caller projection and mathematical correctness are separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceJointCallerInsertionHistory (layout : SourceRedSeqStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceJointCallerInsertionHistory layout state state
  | updates {before middle after : OwnedHeap}
      (head : SourceJointCallerUpdateHistory layout before middle)
      (tail : SourceJointCallerInsertionHistory layout middle after) : SourceJointCallerInsertionHistory layout before after
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {x y : Int} {mode : Bool} {outcome : SourceLnfInsertionOutcome}
      (head : SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf x y mode before middle outcome)
      (tail : SourceJointCallerInsertionHistory layout middle after) : SourceJointCallerInsertionHistory layout before after

theorem sourceJointCallerInsertionHistory_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (run : SourceJointCallerInsertionHistory layout before after) : SourceJointCallerMemory after layout := by
  induction run with
  | done => exact memory
  | updates head tail ih => exact ih (sourceJointCallerUpdateHistory_memory memory head)
  | insertion head tail ih => exact ih (sourceJointCallerMemory_insertion memory head)

theorem sourceJointCallerConstructorInsertionHistory_current {origin initialized before : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (updates : SourceJointCallerInsertionHistory layout initialized before) : SourceJointCallerMemory before layout :=
  sourceJointCallerInsertionHistory_memory (sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)) updates

end LNF.Reducible.DfsD3
