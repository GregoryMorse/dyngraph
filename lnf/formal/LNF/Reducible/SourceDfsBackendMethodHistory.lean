module

public import LNF.Reducible.SourceDfsRemoveNodeRun

public section

/-! Actual Tree node/edge and DFS node methods plus literal restores construct
    their chronological provenance. Remaining primitive chunks are explicit
    until graph membership/rebuild/whole caller traces are embedded. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceBackendTransactions_trans {before middle after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (first : SourceBackendTransactionHistory tree children intervals reverse graph before middle)
    (second : SourceBackendTransactionHistory tree children intervals reverse graph middle after) :
    SourceBackendTransactionHistory tree children intervals reverse graph before after := by
  induction first with
  | done => exact second
  | mutate head tail ih => exact .mutate head (ih second)
  | restore head tail ih => exact .restore head (ih second)

inductive SourceBackendMethodHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceBackendMethodHistory tree children intervals reverse graph state state
  | treeNodes {before middle after : OwnedHeap}
      (head : SourceDefaultTreeNodeHistory tree children intervals reverse graph before middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph middle after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after
  | addEdge {before after : OwnedHeap} {middle : Heap} {source target root : Int}
      (head : SourceDefaultTreeAddEdgeRun before.heap tree source target root middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after
  | removeEdge {before after : OwnedHeap} {middle : Heap} {source target root : Int}
      (head : SourceDefaultTreeRemoveEdgeRun before.heap tree source target root middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after
  | addNodeDfs {before middle after : OwnedHeap} {node : Int} {childCell intervalCell : Nat}
      (head : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph middle after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after
  | removeNodeDfs {before middle after : OwnedHeap} {node : Int}
      (head : SourceRemoveNodeDfsRun tree children intervals reverse node before middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph middle after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after
  | primitive {before middle after : OwnedHeap}
      (head : MaintainedBackendHistory tree children intervals reverse graph before middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph middle after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after
  | restore {before middle after : OwnedHeap} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
      (head : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before middle)
      (tail : SourceBackendMethodHistory tree children intervals reverse graph middle after) :
      SourceBackendMethodHistory tree children intervals reverse graph before after

theorem sourceBackendMethodHistory_transactions {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceBackendMethodHistory tree children intervals reverse graph before after) :
    SourceBackendTransactionHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | treeNodes head tail ih =>
    have history := sourceTreeNodeHistory_transactions storage head
    exact sourceBackendTransactions_trans history (ih (sourceBackendTransactions_projection storage history))
  | addEdge head tail ih =>
    have history := sourceTreeAddEdge_history storage head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | removeEdge head tail ih =>
    have history := sourceTreeRemoveEdge_history storage head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | addNodeDfs head tail ih =>
    have history := sourceAddNodeDfs_history storage head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | removeNodeDfs head tail ih =>
    have history := sourceRemoveNodeDfs_history storage head
    exact .mutate history (ih (maintainedHistory_projection storage history))
  | primitive head tail ih => exact .mutate head (ih (maintainedHistory_projection storage head))
  | restore head tail ih => exact .restore head (ih (sourceDfsRestore_maintained storage head))

theorem sourceBackendMethodHistory_projection {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceBackendMethodHistory tree children intervals reverse graph before after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  sourceBackendTransactions_projection storage (sourceBackendMethodHistory_transactions storage run)

end LNF.Reducible.DfsD3
