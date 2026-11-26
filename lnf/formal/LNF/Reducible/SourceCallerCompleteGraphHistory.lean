module

public import LNF.Reducible.SourceCallerDeletionRootKey

public section

/-! Finite sequences of COMPLETE actual root1 insertion/deletion calls.
    All modeled returned/error outcomes; no unrestricted primitive history.
    Driver exception continuation/existence and semantic validity are open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRedSeqCompleteCallsHistory (layout : SourceRedSeqStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceRedSeqCompleteCallsHistory layout state state
  | insertion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
      (head : SourceRedSeqInsertionRun layout capture source target before middle outcome)
      (tail : SourceRedSeqCompleteCallsHistory layout middle after) : SourceRedSeqCompleteCallsHistory layout before after
  | deletion {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture} {source target : Int} {outcome : SourceRedSeqDeletionOutcome}
      (head : SourceRedSeqDeletionRun layout capture 1 source target before middle outcome)
      (tail : SourceRedSeqCompleteCallsHistory layout middle after) : SourceRedSeqCompleteCallsHistory layout before after

theorem sourceRedSeqCompleteCallsHistory_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (calls : SourceRedSeqCompleteCallsHistory layout before after) : SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  induction calls with
  | done => exact ⟨memory,domain⟩
  | insertion head tail ih => exact ih (sourceRedSeqInsertionRun_memory memory head) (sourceRedSeqInsertionRun_graphDomain memory different domain head)
  | deletion head tail ih =>
    have current := sourceRedSeqDeletionRun_result memory different domain head
    exact ih current.1 current.2

theorem sourceRedSeqCompleteCallsHistory_root1Reads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer 1) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor))
    (calls : SourceRedSeqCompleteCallsHistory layout before after) :
    readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference predecessor) := by
  induction calls with
  | done => exact ⟨succRead,predRead⟩
  | insertion head tail ih =>
    have keys := sourceRedSeqInsertionRun_root1Reads memory different succRead predRead head
    exact ih (sourceRedSeqInsertionRun_memory memory head) (sourceRedSeqInsertionRun_graphDomain memory different domain head) keys.1 keys.2
  | deletion head tail ih =>
    have keys := sourceRedSeqDeletionRun_rootReads memory different succRead predRead head
    have current := sourceRedSeqDeletionRun_result memory different domain head
    exact ih current.1 current.2 keys.1 keys.2

theorem sourceRedSeqStateRun_completeCalls_graphDomain {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout ∧
      readSubscript after.heap (.reference layout.successors) (.integer 1) = some (.reference layout.successorCell) ∧
      readSubscript after.heap (.reference layout.predecessors) (.integer 1) = some (.reference layout.predecessorCell) := by
  have initial := sourceRedSeqStateRun_memory live init
  have memory := sourceRedSeqStateMemory_current initial
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceRedSeqStateRun_graphDomain live init
  have result := sourceRedSeqCompleteCallsHistory_graphDomain memory different domain calls
  have keys := sourceRedSeqCompleteCallsHistory_root1Reads memory different domain
    (sourceCallerRootGraphMemory_rootRead initial.successors) (sourceCallerRootGraphMemory_rootRead initial.predecessors) calls
  exact ⟨result.1,result.2,keys⟩

end LNF.Reducible.DfsD3
