module

public import LNF.Reducible.SourceCrosscheckDiagnostic

public section

/-! Enabled deletion crosscheck through its actual verdict branch. Both
    original data and owner transport are derived through the SAME prefix.
    Explicit ValueError control is logical; diagnostic sort/interpreter
    correspondence remains qualified by SourceCrosscheckDiagnostic. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceCrosscheckDeletionPrefixRun (tree children intervals reverse succ pred : Nat) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | replay {captured deleted probed checked restored after : OwnedHeap} {verdict : Bool}
      {snapshot : DfsRestoreInputs} {tuple childTemporary intervalTemporary : Nat}
      (save : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
      (remove : SourceCallerEdgeRun .remove succ pred source target captured deleted)
      (probe : SourceDeletionWholeRun tree children intervals reverse succ pred source target deleted probed)
      (oracle : SourceOfflineTarjanRun pred tree intervals reverse probed checked verdict)
      (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary checked restored)
      (reinsert : SourceCallerEdgeRun .add succ pred source target restored after) :
      SourceCrosscheckDeletionPrefixRun tree children intervals reverse succ pred source target before after verdict

theorem sourceCrosscheckDeletionPrefixRun_data {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {source target : Int} {verdict : Bool} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceCrosscheckDeletionPrefixRun tree children intervals reverse succ pred source target before after verdict) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      after.heap succ = before.heap succ ∧ after.heap pred = before.heap pred ∧
      (∀ address, before.owners address = some graphSuccessorRole → nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after tree children intervals reverse succ pred := by
  cases run with
  | replay save remove probe oracle restore reinsert => exact sourceCrosscheckDeletionReplay_data storage reads save remove probe oracle restore reinsert

theorem sourceCrosscheckDeletionPrefixRun_oldGraphOwners {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {source target : Int} {verdict : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCrosscheckDeletionPrefixRun tree children intervals reverse succ pred source target before after verdict) :
    ∀ address, before.owners address = some graphSuccessorRole → after.owners address = some graphSuccessorRole := by
  cases run with
  | replay save remove probe oracle restore reinsert =>
    have initial := callerGraphStorage_successors storage
    have captured := sourceDfsSnapshot_maintained initial save
    have captureGraph := sourceDfsSnapshot_graphFrame initial save
    have capturedCaller : CallerGraphStorage _ tree children intervals reverse succ pred :=
      ⟨captured.core, graphPayloadFrame_registry storage.successors captureGraph, graphPayloadFrame_registry storage.predecessors captureGraph⟩
    have deleted := callerGraphStorage_successors (sourceCallerEdgeRun_storage capturedCaller remove)
    have effect := sourceDeletionWhole_effect deleted probe
    have probed := deletionEffect_storage deleted effect
    have oracleMemory := sourceOfflineTarjanRun_memory probed.core.live oracle
    have probeGraph := sourceDeletionWhole_graphFrame deleted
      (by
        have child := sourcePrimitiveHistory_succField initial (sourceDfsSnapshot_childField save) (sourceDfsSnapshot_history initial save)
        obtain ⟨entries, order, typed⟩ := captured.core.fields.attributes
        have frame := sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial
        simpa only [readAttribute, frame] using child) probe
    have probedCaller : CallerGraphStorage _ tree children intervals reverse succ pred :=
      ⟨probed.core, graphPayloadFrame_registry (sourceCallerEdgeRun_storage capturedCaller remove).successors probeGraph,
        graphPayloadFrame_registry (sourceCallerEdgeRun_storage capturedCaller remove).predecessors probeGraph⟩
    have checked := callerGraphStorage_successors (sourceOfflineTarjanRun_callerStorage probedCaller oracle).1
    intro address owned
    have first := maintainedHistory_oldOwners initial (sourceDfsSnapshot_history initial save) address graphSuccessorRole owned
    have second := first
    rw [← sourceCallerEdgeRun_owners remove] at second
    have third := effect.2 address graphSuccessorRole second
    have fourth := oracleMemory.owners address graphSuccessorRole third
    have fifth := (sourceDfsRestore_graphFrame checked restore address graphSuccessorRole fourth
      (by simp [GraphPayloadRegion, graphSuccessorRole])).2.trans fourth
    rw [sourceCallerEdgeRun_owners reinsert]
    exact fifth

inductive SourceCrosscheckDeletionRun (tree children intervals reverse succ pred : Nat) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → SourceCrosscheckOutcome → Prop where
  | check {replayed after : OwnedHeap} {verdict : Bool} {outcome : SourceCrosscheckOutcome}
      (replay : SourceCrosscheckDeletionPrefixRun tree children intervals reverse succ pred source target before replayed verdict)
      (finish : SourceCrosscheckVerdictRun succ source target verdict replayed after outcome) :
      SourceCrosscheckDeletionRun tree children intervals reverse succ pred source target before after outcome

theorem sourceCrosscheckDeletionRun_data {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {source target : Int} {outcome : SourceCrosscheckOutcome} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceCrosscheckDeletionRun tree children intervals reverse succ pred source target before after outcome) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      after.heap succ = before.heap succ ∧ after.heap pred = before.heap pred ∧
      (∀ address, before.owners address = some graphSuccessorRole → nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after tree children intervals reverse succ pred := by
  cases run with
  | @check replayed after verdict outcome replay finish =>
    obtain ⟨currentReads, currentTree, currentSucc, currentPred, currentMembers, currentStorage⟩ := sourceCrosscheckDeletionPrefixRun_data storage reads replay
    have owners := sourceCrosscheckDeletionPrefixRun_oldGraphOwners storage replay
    have memory := sourceCrosscheckVerdictRun_memory currentStorage.core.live finish
    obtain ⟨entries, order, treeTyped⟩ := currentReads.treeTyped
    obtain ⟨succEntries, succOrder, succTyped⟩ := currentStorage.successors.typed
    obtain ⟨predEntries, predOrder, predTyped⟩ := currentStorage.predecessors.typed
    refine ⟨dfsSnapshotReads_nonSetFrame currentReads (fun address object typed nonSet => memory.objects address object typed),
      (memory.objects _ _ treeTyped).trans currentTree, (memory.objects _ _ succTyped).trans currentSucc,
      (memory.objects _ _ predTyped).trans currentPred, ?_, sourceCrosscheckVerdictRun_callerStorage currentStorage finish⟩
    intro address owned
    obtain ⟨object, typed⟩ := currentStorage.core.live address graphSuccessorRole (owners address owned)
    have frame := memory.objects _ _ typed
    have members : nativeSetMembers after.heap address = nativeSetMembers replayed.heap address := by
      funext candidate
      simp only [nativeSetMembers, nativeIntSetContains, frame]
    exact members.trans (currentMembers address owned)

end LNF.Reducible.DfsD3
