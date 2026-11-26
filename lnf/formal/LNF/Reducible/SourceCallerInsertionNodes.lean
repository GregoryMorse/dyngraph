module

public import LNF.Reducible.SourceCrosscheckInsertionControl

public section

/-! Literal (a,b) endpoint registration and root1 cleanup. All graph writes,
    DFS node effects and current l/d operands occur in source order. This
    derives current metadata; original pre-registration node/clock rollback
    and arbitrary reachable caller validity remain separate data obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerMemory_dfsAddNode {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int} {childCell intervalCell : Nat}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceAddNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node childCell intervalCell before after) : SourceJointCallerMemory after layout := by
  have current := sourceAddNodeDfs_maintained (callerGraphStorage_successors memory.storage) run
  have pred := sourceAddNodeDfs_maintained (callerGraphStorage_predecessors memory.storage) run
  have frame := sourceAddNodeDfs_snapshotFrame (callerGraphStorage_successors memory.storage) run
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨⟨current.core,current.graph,pred.graph⟩,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

theorem sourceJointCallerMemory_dfsRemoveNode {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRemoveNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node before after) : SourceJointCallerMemory after layout := by
  have current := sourceRemoveNodeDfs_maintained (callerGraphStorage_successors memory.storage) run
  have pred := sourceRemoveNodeDfs_maintained (callerGraphStorage_predecessors memory.storage) run
  have frame := sourceRemoveNodeDfs_snapshotFrame (callerGraphStorage_successors memory.storage) run
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨⟨current.core,current.graph,pred.graph⟩,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

inductive SourceCallerInsertionRegisterRun (layout : SourceRedSeqStateLayout) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | register {succState predState dfsState after : OwnedHeap} {succCell predCell childCell intervalCell : Nat}
      (succ : SourceGraphCellStoreRun layout.successors node succCell [] before succState)
      (pred : SourceGraphCellStoreRun layout.predecessors node predCell [] succState predState)
      (operands : sourceCallerDfsOperands predState.heap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse))
      (dfs : SourceAddNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node childCell intervalCell predState dfsState)
      (lnf : SourceLnfAddNodeRun layout.lnf.tuple node dfsState after) : SourceCallerInsertionRegisterRun layout node before after

theorem sourceCallerInsertionRegisterRun_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterRun layout node before after) : SourceJointCallerMemory after layout := by
  cases run with
  | register succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    exact sourceJointCallerMemory_writeHistory third (sourceLnfAddNodeRun_history third.lnf lnf)

inductive SourceCallerInsertionRegisterLoop (layout : SourceRedSeqStateLayout) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceCallerInsertionRegisterLoop layout [] state state
  | present {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceGraphKeyContains before.heap layout.successors node = some true)
      (tail : SourceCallerInsertionRegisterLoop layout rest before after) : SourceCallerInsertionRegisterLoop layout (node :: rest) before after
  | fresh {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (guard : sourceGraphKeyContains before.heap layout.successors node = some false)
      (head : SourceCallerInsertionRegisterRun layout node before middle)
      (tail : SourceCallerInsertionRegisterLoop layout rest middle after) : SourceCallerInsertionRegisterLoop layout (node :: rest) before after

theorem sourceCallerInsertionRegisterLoop_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterLoop layout nodes before after) : SourceJointCallerMemory after layout := by
  induction run with
  | done => exact memory
  | present guard tail ih => exact ih memory
  | fresh guard head tail ih => exact ih (sourceCallerInsertionRegisterRun_memory memory head)

@[expose] def sourceCallerInsertionCleanupGuard (heap : Heap) (succ pred : Nat) (node : Int) : Option Bool := do
  if node = 1 then return false
  let present ← sourceGraphKeyContains heap succ node
  if !present then return false
  let .reference predCell ← readSubscript heap (.reference pred) (.integer node) | none
  let predLength ← deletionSetLength heap predCell
  if predLength ≠ 0 then return false
  let .reference succCell ← readSubscript heap (.reference succ) (.integer node) | none
  let succLength ← deletionSetLength heap succCell
  return succLength = 0

inductive SourceCallerInsertionCleanupRun (layout : SourceRedSeqStateLayout) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | cleanup {succHeap predHeap : Heap} {dfsState after : OwnedHeap}
      (succ : dictionaryDelete before.heap (.reference layout.successors) node = some succHeap)
      (pred : dictionaryDelete succHeap (.reference layout.predecessors) node = some predHeap)
      (operands : sourceCallerDfsOperands predHeap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse))
      (dfs : SourceRemoveNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node ⟨predHeap,before.owners⟩ dfsState)
      (lnf : SourceLnfRemoveNodeCallRun layout.lnf.tuple node dfsState after) : SourceCallerInsertionCleanupRun layout node before after

theorem sourceCallerInsertionCleanupRun_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupRun layout node before after) : SourceJointCallerMemory after layout := by
  cases run with
  | cleanup succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have third := sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs
    exact sourceJointCallerMemory_writeHistory third (sourceLnfRemoveNodeCallRun_history third.lnf lnf)

inductive SourceCallerInsertionCleanupLoop (layout : SourceRedSeqStateLayout) : List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceCallerInsertionCleanupLoop layout [] state state
  | skip {node : Int} {rest : List Int} {before after : OwnedHeap}
      (guard : sourceCallerInsertionCleanupGuard before.heap layout.successors layout.predecessors node = some false)
      (tail : SourceCallerInsertionCleanupLoop layout rest before after) : SourceCallerInsertionCleanupLoop layout (node :: rest) before after
  | remove {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (guard : sourceCallerInsertionCleanupGuard before.heap layout.successors layout.predecessors node = some true)
      (head : SourceCallerInsertionCleanupRun layout node before middle)
      (tail : SourceCallerInsertionCleanupLoop layout rest middle after) : SourceCallerInsertionCleanupLoop layout (node :: rest) before after

theorem sourceCallerInsertionCleanupLoop_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupLoop layout nodes before after) : SourceJointCallerMemory after layout := by
  induction run with
  | done => exact memory
  | skip guard tail ih => exact ih memory
  | remove guard head tail ih => exact ih (sourceCallerInsertionCleanupRun_memory memory head)

end LNF.Reducible.DfsD3
