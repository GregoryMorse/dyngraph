module

public import LNF.Reducible.SourceRedSeqDeletionCaller

public section

/-! Actual root parameter guard retains BOTH original root references. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerDeletionCleanupLoop_rootReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    {successor predecessor : Nat} {root : Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer root) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer root) = some (.reference predecessor))
    (run : SourceCallerDeletionCleanupLoop layout root nodes before after) :
    readSubscript after.heap (.reference layout.successors) (.integer root) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer root) = some (.reference predecessor) := by
  induction run with
  | done => exact ⟨succRead,predRead⟩
  | skip guard tail ih => exact ih memory succRead predRead
  | @remove node rest initial middle final guard head tail ih =>
    have notRoot : node ≠ root := by
      intro same
      subst node
      rw [sourceCallerDeletionCleanupGuard_root] at guard
      cases guard
    have queries := sourceCallerInsertionCleanupRun_otherKeys memory differentDictionaries (Ne.symm notRoot) head
    exact ih (sourceCallerInsertionCleanupRun_memory memory head) (queries.1.trans succRead) (queries.2.trans predRead)

theorem sourceRedSeqDeletionRun_rootReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : Int} {outcome : SourceRedSeqDeletionOutcome} {successor predecessor : Nat}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (succRead : readSubscript before.heap (.reference layout.successors) (.integer root) = some (.reference successor))
    (predRead : readSubscript before.heap (.reference layout.predecessors) (.integer root) = some (.reference predecessor))
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome) :
    readSubscript after.heap (.reference layout.successors) (.integer root) = some (.reference successor) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer root) = some (.reference predecessor) := by
  cases run with
  | @accepted deleted bound final data childField reads remove binder cleanup =>
    have deletedMemory := sourceJointCallerMemory_edge memory remove
    have deletedKeys := sourceCallerEdgeRun_keyReads memory succRead predRead remove
    have deletedField : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
      simpa only [readAttribute,sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial] using childField
    have bound := sourceRedSeqDeletionBinderRun_result deletedMemory deletedField (sourceCallerEdgeRun_dfsReads reads remove) binder
    have boundKeys := graphPayloadFrame_callerKeyReads deletedMemory deletedKeys.1 deletedKeys.2 bound.2.1
    exact sourceCallerDeletionCleanupLoop_rootReads bound.1 different boundKeys.1 boundKeys.2 cleanup
  | caught reads remove binder reinsert crosscheck =>
    have result := sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck
    exact ⟨by simpa only [readSubscript,result.2.2.1] using succRead,
      by simpa only [readSubscript,result.2.2.2.1] using predRead⟩

end LNF.Reducible.DfsD3
