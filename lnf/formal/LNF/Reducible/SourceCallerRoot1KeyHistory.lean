module

public import LNF.Reducible.SourceCallerInsertionRoot1Key

public section

/-! Finite sequences of complete source insertion calls, including every
    outcome. This is root-reference retention, not paired-key or Jungle legality
    and not a claim that the program catches exceptions and continues. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRedSeqInsertionCallsHistory (layout : SourceRedSeqStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceRedSeqInsertionCallsHistory layout state state
  | step {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int}
      {outcome : SourceRedSeqInsertionOutcome}
      (head : SourceRedSeqInsertionRun layout capture source target before middle outcome)
      (tail : SourceRedSeqInsertionCallsHistory layout middle after) :
      SourceRedSeqInsertionCallsHistory layout before after

theorem sourceRedSeqInsertionCallsHistory_root1Reads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer 1) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor))
    (calls : SourceRedSeqInsertionCallsHistory layout before after) :
    SourceJointCallerMemory after layout ∧
    readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor) := by
  induction calls with
  | done => exact ⟨memory,succRead,predRead⟩
  | step head tail ih =>
    have reads := sourceRedSeqInsertionRun_root1Reads memory differentDictionaries succRead predRead head
    exact ih (sourceRedSeqInsertionRun_memory memory head) reads.1 reads.2

theorem sourceRedSeqStateRun_insertionCalls_root1Reads {origin initd after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initd)
    (calls : SourceRedSeqInsertionCallsHistory layout initd after) :
    SourceJointCallerMemory after layout ∧
    readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference layout.successorCell) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference layout.predecessorCell) := by
  have initial := sourceRedSeqStateRun_memory live init
  exact sourceRedSeqInsertionCallsHistory_root1Reads (sourceRedSeqStateMemory_current initial)
    (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2)
    (sourceCallerRootGraphMemory_rootRead initial.successors)
    (sourceCallerRootGraphMemory_rootRead initial.predecessors) calls

theorem sourceRedSeqStateRun_insertionCalls_root1Keys {origin initd after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initd)
    (calls : SourceRedSeqInsertionCallsHistory layout initd after) :
    sourceGraphKeyContains after.heap layout.successors 1 = some true ∧
    sourceGraphKeyContains after.heap layout.predecessors 1 = some true := by
  have current := sourceRedSeqStateRun_insertionCalls_root1Reads live init calls
  exact ⟨sourceGraphKeyContains_reference current.1.storage.successors.typed current.2.1,
    sourceGraphKeyContains_reference current.1.storage.predecessors.typed current.2.2⟩

end LNF.Reducible.DfsD3
