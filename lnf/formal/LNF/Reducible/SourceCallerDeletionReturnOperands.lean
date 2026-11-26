module

public import LNF.Reducible.SourceDfsRebuildReturnFrame
public import LNF.Reducible.SourceCallerDfsTuple
public import LNF.Reducible.SourceCallerOuterEnvironment

public section

/-! Actual whole-rebuild tuple, not the init_dfs tuple at private role34.
Both caller snapshot branches protect its contents through actual deletion
and graph rollback. The next environment is evaluated on the final heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

structure SourceRebuildReturnMemory (state : OwnedHeap) (tuple tree intervals reverse : Nat) : Prop where
  owned : state.owners tuple = some (.privateStorage 14)
  typed : state.heap tuple = some (.array (sourceCallerDfsTuple tree intervals reverse))

theorem sourceWholeRebuild_returnMemory {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    ∃ tuple, SourceRebuildReturnMemory after tuple layout.tree intervals reverse := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    exact ⟨_, (allocateOwned_new_role returnTuple).1, (allocateOwned_new_role returnTuple).2⟩

private theorem operands {state : OwnedHeap} {tuple tree intervals reverse : Nat}
    (memory : SourceRebuildReturnMemory state tuple tree intervals reverse) :
    sourceCallerDfsOperands state.heap tuple = some (tree, intervals, reverse) := by
  simp [sourceCallerDfsOperands, readSubscript, memory.typed, sourceCallerDfsTuple]

private theorem regionMemory {before after : OwnedHeap} {tuple tree intervals reverse : Nat}
    (memory : SourceRebuildReturnMemory before tuple tree intervals reverse)
    (frame : RebuildReturnFrame before after) : SourceRebuildReturnMemory after tuple tree intervals reverse := by
  have current := frame tuple (.privateStorage 14) memory.owned (by simp [RebuildReturnRegion])
  exact ⟨current.2.trans memory.owned, current.1.trans memory.typed⟩

private theorem edgeMemory {before after : OwnedHeap} {tuple tree intervals reverse succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (memory : SourceRebuildReturnMemory before tuple tree intervals reverse)
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    SourceRebuildReturnMemory after tuple tree intervals reverse := by
  exact ⟨by rw [sourceCallerEdgeRun_owners run]; exact memory.owned,
    (sourceCallerEdgeRun_nonSetFrame run _ _ memory.typed trivial).trans memory.typed⟩

private theorem prepareMemory {before after : OwnedHeap} {tuple tree children intervals reverse graph : Nat}
    {x y : Int} {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : SourceRebuildReturnMemory before tuple tree intervals reverse)
    (run : SourceCallerDeletionPrepareRun tree children intervals reverse x y before kind moved snapshot after) :
    SourceRebuildReturnMemory after tuple tree intervals reverse ∧
    MaintainedBackendStorage after tree children intervals reverse graph ∧
    readAttribute after.heap (.reference tree) "succ" = some (.reference children) := by
  cases run with
  | skipped => exact ⟨memory, storage, field⟩
  | captured classify subtree capture =>
    have first := regionMemory memory (returnTuple_sourceDeletionSubtree_graphFrame storage subtree)
    have history := sourceDeletionSubtree_history (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) subtree
    have current := maintainedHistory_projection storage history
    have frame := sourceDfsSnapshot_ownedFrame current capture
    have second : SourceRebuildReturnMemory _ tuple tree intervals reverse :=
      ⟨(frame _ _ first.owned trivial).2.trans first.owned, (frame _ _ first.owned trivial).1.trans first.typed⟩
    exact ⟨second, sourceDfsSnapshot_maintained current capture,
      sourcePrimitiveHistory_succField current (sourcePrimitiveHistory_succField storage field history)
        (sourceDfsSnapshot_history current capture)⟩

theorem sourceCallerDeletionRollback_returnOperands {before deleted captured probed restored after : OwnedHeap}
    {tuple tree children intervals reverse succ pred : Nat} {x y : Int}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : SourceRebuildReturnMemory before tuple tree intervals reverse)
    (remove : SourceCallerEdgeRun .remove succ pred x y before deleted)
    (prepare : SourceCallerDeletionPrepareRun tree children intervals reverse x y deleted kind moved snapshot captured)
    (probe : SourceDeletionWholeRun tree children intervals reverse succ pred x y captured probed)
    (restore : SourceCallerMaybeRestoreRun tree children intervals reverse snapshot probed restored)
    (reinsert : SourceCallerEdgeRun .add succ pred x y restored after) :
    SourceRebuildReturnMemory after tuple tree intervals reverse ∧
      sourceCallerDfsOperands after.heap tuple = some (tree, intervals, reverse) := by
  have removed := edgeMemory memory remove
  have deletedStorage := callerGraphStorage_successors (sourceCallerEdgeRun_storage storage remove)
  obtain ⟨entries, order, typed⟩ := storage.core.fields.attributes
  have treeFrame := sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial
  have deletedField : readAttribute deleted.heap (.reference tree) "succ" = some (.reference children) := by
    simpa only [readAttribute, treeFrame] using field
  obtain ⟨preparedMemory, preparedStorage, preparedField⟩ := prepareMemory deletedStorage deletedField removed prepare
  have probedMemory := regionMemory preparedMemory (returnTuple_sourceDeletionWhole_graphFrame preparedStorage preparedField probe)
  have probedStorage := deletionEffect_storage preparedStorage (sourceDeletionWhole_effect preparedStorage probe)
  have restoredMemory : SourceRebuildReturnMemory restored tuple tree intervals reverse := by
    cases restore with
    | skipped => exact probedMemory
    | restored actual =>
      have frame := sourceDfsRestore_privateFrame probedStorage actual tuple 14 probedMemory.owned
      exact ⟨frame.2.trans probedMemory.owned, frame.1.trans probedMemory.typed⟩
  have finalMemory := edgeMemory restoredMemory reinsert
  exact ⟨finalMemory, operands finalMemory⟩

theorem sourceCallerDeletionRollback_nextBindings {N : Type u} {layout : SourceLoopLayout N}
    {before deleted captured probed restored after : OwnedHeap} {tuple pred : Nat} {x y : Int}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (field : readAttribute before.heap (.reference layout.children.tree) "succ" = some (.reference layout.children.dictionary))
    (memory : SourceRebuildReturnMemory before tuple layout.children.tree layout.intervals layout.reverse)
    (remove : SourceCallerEdgeRun .remove layout.graph pred x y before deleted)
    (prepare : SourceCallerDeletionPrepareRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse x y deleted kind moved snapshot captured)
    (probe : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred x y captured probed)
    (restore : SourceCallerMaybeRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot probed restored)
    (reinsert : SourceCallerEdgeRun .add layout.graph pred x y restored after) (source target : N) :
    ∃ env, sourceDfsOuterCallEnvironment after.heap tuple layout.graph (layout.children.label source) (layout.children.label target) = some env ∧
      SourceOuterBindings env layout source target ∧
      SourceOuterBindings (bindEnvironment env "pred" (.reference pred)) layout source target := by
  have current := (sourceCallerDeletionRollback_returnOperands storage field memory remove prepare probe restore reinsert).2
  have evaluated : ∃ env, sourceDfsOuterCallEnvironment after.heap tuple layout.graph
      (layout.children.label source) (layout.children.label target) = some env := by
    simp [sourceDfsOuterCallEnvironment, current]
  obtain ⟨env, run⟩ := evaluated
  exact ⟨env, run, sourceDfsOuterCallEnvironment_bindings current run,
    sourceDfsOuterCallEnvironment_deletionBindings current run⟩

end LNF.Reducible.DfsD3
