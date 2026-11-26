module

public import LNF.Reducible.SourceLnfDeletionFields

public section

/-! Current deletion prepare/probe metadata from actual source effects.
    BEFORE succ-field representation is explicit, never an AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerMemory_subtree {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {target : Int} {vc : Nat}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceDeletionSubtreeRun layout.dfs.tree target before vc after) :
    SourceJointCallerMemory after layout ∧ SnapshotPayloadFrame before after ∧ GraphPayloadFrame before after ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have initial := callerGraphStorage_successors memory.storage
  have current := maintainedHistory_projection initial (sourceDeletionSubtree_history run)
  have frame := sourceDeletionSubtree_snapshotFrame initial run
  have graph := sourceDeletionSubtree_graphFrame initial run
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
  exact ⟨⟨⟨current.core,graphPayloadFrame_registry memory.storage.successors graph,graphPayloadFrame_registry memory.storage.predecessors graph⟩,
      sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
      sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
      tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩,
    frame,graph,sourceCallerSubtree_existingFrame run _ _ typed⟩

theorem sourceCallerDeletionPrepareRun_memory {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceCallerDeletionPrepareRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse source target before kind moved snapshot after) :
    SourceJointCallerMemory after layout ∧ SnapshotPayloadFrame before after ∧ GraphPayloadFrame before after ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | skipped => exact ⟨memory,fun _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ => ⟨rfl,rfl⟩,rfl⟩
  | captured classify subtree save =>
    have first := sourceJointCallerMemory_subtree memory subtree
    have all := sourceDfsSnapshot_ownedFrame (callerGraphStorage_successors first.1.storage) save
    have frame : SnapshotPayloadFrame _ _ := fun _ _ owned _ => all _ _ owned trivial
    have graph := sourceDfsSnapshot_graphFrame (callerGraphStorage_successors first.1.storage) save
    obtain ⟨entries,order,typed⟩ := first.1.storage.core.fields.attributes
    exact ⟨sourceJointCallerMemory_snapshot first.1 save,snapshotPayloadFrame_trans first.2.1 frame,
      graphPayloadFrame_trans first.2.2.1 graph,(sourceDfsSnapshot_existingFrame save _ _ typed).trans first.2.2.2⟩

theorem sourceJointCallerMemory_deletionDfs {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (run : SourceDeletionWholeRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after) :
    SourceJointCallerMemory after layout ∧ SnapshotPayloadFrame before after ∧ GraphPayloadFrame before after ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  have initial := callerGraphStorage_successors memory.storage
  have effect := sourceDeletionWhole_effect initial run
  have current := deletionEffect_storage initial effect
  have frame := sourceDeletionWhole_snapshotFrame initial childField run
  have graph := sourceDeletionWhole_graphFrame initial childField run
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
  exact ⟨⟨⟨current.core,graphPayloadFrame_registry memory.storage.successors graph,graphPayloadFrame_registry memory.storage.predecessors graph⟩,
      sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
      sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
      tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩,
    frame,graph,sourceMaintainedHistory_attributeFrame initial typed effect.1⟩

end LNF.Reducible.DfsD3
