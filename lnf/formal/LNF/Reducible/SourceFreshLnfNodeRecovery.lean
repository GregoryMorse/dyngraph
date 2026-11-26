module

public import LNF.Reducible.SourceCallerNodeGraphFrames

public section

/-! Fresh LNF node-key recovery. The algebraic middle frame is DERIVED by
    the actual registration/paired edge/probe/restore/crosscheck/withdraw/
    cleanup composition below. Ordinary BEFORE key/order absence is explicit;
    complete caller-domain and Tree/clock inverse remain separate clauses. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfOutsideFrame_graphPayload {before after : OwnedHeap}
    (frame : SourceLnfOutsideFrame before after) : GraphPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp [GraphPayloadRegion] at member
  rename_i token
  rcases member with rfl | rfl <;> exact frame _ _ owned (by simp [SourceLnfOutsideRegion])

theorem sourceLnfFreshNode_add_remove_fields {before added prepared after : OwnedHeap} {layout : SourceLnfStateLayout} {node : Int}
    {headers types : Int → Option Value} {headerOrder typeOrder : List Int}
    (memory : SourceLnfStateMemory before layout)
    (headerTyped : before.heap layout.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.types = some (.dictionary types typeOrder))
    (headerAbsent : headers node = none) (typeAbsent : types node = none)
    (headerOrderAbsent : node ∉ headerOrder) (typeOrderAbsent : node ∉ typeOrder)
    (add : SourceLnfAddNodeRun layout.tuple node before added)
    (middle : SourceLnfStateFrame added prepared layout)
    (remove : SourceLnfRemoveNodeCallRun layout.tuple node prepared after) : SourceLnfStateFrame before after layout := by
  have preparedMemory := sourceLnfStateMemory_afterFrame (sourceLnfAddNodeRun_memory memory add) middle
  have different := sourceLnfStateMemory_nonalias memory (first := layout.headers) (second := layout.types)
    (firstToken := 31) (secondToken := 32) (by simp [sourceLnfStateCells]) (by simp [sourceLnfStateCells]) (by decide)
  cases add with
  | add headerRead typeRead headerWrite typeWrite =>
    have headerOperand := Option.some.inj (headerRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.1)
    have typeOperand := Option.some.inj (typeRead.symm.trans (sourceLnfStateMemory_tupleReads memory).2.2.1)
    subst_vars
    cases remove with
    | remove headerRead' typeRead' headerDelete typeDelete =>
      have headerOperand' := Option.some.inj (headerRead'.symm.trans (sourceLnfStateMemory_tupleReads preparedMemory).2.1)
      have typeOperand' := Option.some.inj (typeRead'.symm.trans (sourceLnfStateMemory_tupleReads preparedMemory).2.2.1)
      subst_vars
      have recovered := dictionaryWrite_delete_fresh_pair different headerTyped typeTyped headerAbsent typeAbsent
        headerOrderAbsent typeOrderAbsent headerWrite typeWrite
        (middle layout.headers 31 (by simp [sourceLnfStateCells])).1 (middle layout.types 32 (by simp [sourceLnfStateCells])).1 headerDelete typeDelete
      intro address token member
      have current := middle address token member
      by_cases header : address = layout.headers
      · subst address
        exact ⟨recovered.1,current.2⟩
      · by_cases kind : address = layout.types
        · subst address
          exact ⟨recovered.2,current.2⟩
        · have first := dictionaryWrite_addressFrame headerWrite header
          have second := dictionaryWrite_addressFrame typeWrite kind
          have third := dictionaryDelete_addressFrame headerDelete header
          have fourth := dictionaryDelete_addressFrame typeDelete kind
          exact ⟨fourth.trans (third.trans (current.1.trans (second.trans first))),current.2⟩

theorem sourceCallerInsertionRegisterRun_lnfPrefix {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ prepared, SourceJointCallerMemory prepared layout ∧ SourceLnfStateFrame before prepared layout.lnf ∧
      SourceLnfAddNodeRun layout.lnf.tuple node prepared after := by
  cases run with
  | register succ pred operands dfs lnf =>
    have firstFrame := sourceGraphMutation_snapshotFrame memory.storage.core.live memory.storage.successors (.freshEmpty succ)
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have secondFrame := sourceGraphMutation_snapshotFrame first.storage.core.live first.storage.predecessors (.freshEmpty pred)
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have thirdFrame := sourceAddNodeDfs_snapshotFrame (callerGraphStorage_successors second.storage) dfs
    exact ⟨_,sourceJointCallerMemory_dfsAddNode second dfs,
      sourceLnfStateMemory_payloadFrame memory.lnf (snapshotPayloadFrame_trans firstFrame (snapshotPayloadFrame_trans secondFrame thirdFrame)),lnf⟩

theorem sourceCallerInsertionCleanupRun_lnfPrefix {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupRun layout node before after) :
    ∃ prepared, SourceJointCallerMemory prepared layout ∧ SourceLnfStateFrame before prepared layout.lnf ∧
      SourceLnfRemoveNodeCallRun layout.lnf.tuple node prepared after := by
  cases run with
  | cleanup succ pred operands dfs lnf =>
    have firstFrame := sourceGraphMutation_snapshotFrame memory.storage.core.live memory.storage.successors (.deleteKey succ)
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have secondFrame := sourceGraphMutation_snapshotFrame first.storage.core.live first.storage.predecessors (.deleteKey pred)
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have thirdFrame := sourceRemoveNodeDfs_snapshotFrame (callerGraphStorage_successors second.storage) dfs
    exact ⟨_,sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs,
      sourceLnfStateMemory_payloadFrame memory.lnf (snapshotPayloadFrame_trans firstFrame (snapshotPayloadFrame_trans secondFrame thirdFrame)),lnf⟩

theorem sourceCallerSingleFreshReject_lnfFields {before registered inserted withdrawn after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {node source target : Int} {data : DfsSnapshotPayload}
    {headers types : Int → Option Value} {headerOrder typeOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (headerAbsent : headers node = none) (typeAbsent : types node = none)
    (headerOrderAbsent : node ∉ headerOrder) (typeOrderAbsent : node ∉ typeOrder)
    (register : SourceCallerInsertionRegisterRun layout node before registered)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted withdrawn)
    (cleanup : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    SourceJointCallerMemory after layout ∧ SourceLnfStateFrame before after layout.lnf := by
  obtain ⟨addBefore,addMemory,addFrame,add⟩ := sourceCallerInsertionRegisterRun_lnfPrefix memory register
  have registeredMemory := sourceCallerInsertionRegisterRun_memory memory register
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  obtain ⟨removeBefore,removeMemory,removeFrame,remove⟩ := sourceCallerInsertionCleanupRun_lnfPrefix restored.1 cleanup
  have headersFrame := (addFrame layout.lnf.headers 31 (by simp [sourceLnfStateCells])).1
  have typesFrame := (addFrame layout.lnf.types 32 (by simp [sourceLnfStateCells])).1
  have recovered := sourceLnfFreshNode_add_remove_fields addMemory.lnf (headersFrame.trans headerTyped) (typesFrame.trans typeTyped)
    headerAbsent typeAbsent headerOrderAbsent typeOrderAbsent add (sourceLnfStateFrame_trans restored.2.2.2.1 removeFrame) remove
  exact ⟨sourceCallerInsertionCleanupRun_memory restored.1 cleanup,sourceLnfStateFrame_trans addFrame recovered⟩

end LNF.Reducible.DfsD3
