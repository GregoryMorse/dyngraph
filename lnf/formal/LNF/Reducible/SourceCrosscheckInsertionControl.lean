module

public import LNF.Reducible.SourceCallerInsertionDfs
import LNF.Reducible.SourceDfsRestoreTargetData
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Enabled insertion crosscheck: capture, actual insertion replay, mutable
    offline oracle, restore BEFORE diagnostic/return. Graph edge remains
    inserted throughout this crosscheck. No cached verdict or after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceCrosscheckInsertionPrefixRun (tree children intervals reverse succ pred : Nat) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | replay {captured probed checked after : OwnedHeap} {verdict : Bool}
      {snapshot : DfsRestoreInputs} {tuple childTemporary intervalTemporary : Nat}
      (save : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
      (probe : SourceCallerInsertionDfsRun tree children intervals reverse succ source target captured probed)
      (oracle : SourceOfflineTarjanRun pred tree intervals reverse probed checked verdict)
      (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary checked after) :
      SourceCrosscheckInsertionPrefixRun tree children intervals reverse succ pred source target before after verdict

theorem sourceCrosscheckInsertionPrefixRun_data {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {source target : Int}
    {verdict : Bool} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceCrosscheckInsertionPrefixRun tree children intervals reverse succ pred source target before after verdict) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      GraphPayloadFrame before after ∧ CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | replay save probe oracle restore =>
    have initial := callerGraphStorage_successors storage
    have captured := sourceDfsSnapshot_maintained initial save
    have captureGraph := sourceDfsSnapshot_graphFrame initial save
    have capturedCaller : CallerGraphStorage _ tree children intervals reverse succ pred :=
      ⟨captured.core,graphPayloadFrame_registry storage.successors captureGraph,graphPayloadFrame_registry storage.predecessors captureGraph⟩
    have saved := sourceDfsSnapshot_savedMemory initial save
    have contents := sourceDfsSnapshot_contents reads save
    have probeResult := sourceCallerInsertionDfsRun_result capturedCaller probe
    have preserved := sourceCallerInsertionDfsRun_saved capturedCaller saved contents probe
    have oracleResult := sourceOfflineTarjanRun_callerStorage probeResult.1 oracle
    have checked := callerGraphStorage_successors oracleResult.1
    have checkedSaved := sourceOfflineTarjanRun_savedMemory probeResult.1.core.live preserved.1 oracle
    have checkedContents := sourceOfflineTarjanRun_snapshotContents probeResult.1.core.live preserved.2 oracle
    obtain ⟨entries,order,typed⟩ := reads.treeTyped
    have captureTree := sourceDfsSnapshot_existingFrame save _ _ typed
    have probeTree := probeResult.2.2.2
    have oracleTree := sourceOfflineTarjanRun_originalObjects probeResult.1.core.live oracle _ _ (probeTree.trans (captureTree.trans typed))
    have treeBefore := oracleTree.trans (probeTree.trans captureTree)
    have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) treeBefore
    have restored := sourceDfsRestore_targetData checked checkedSaved checkedContents
      reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
    have restoreGraph := sourceDfsRestore_graphFrame checked restore
    have graphFrame := graphPayloadFrame_trans captureGraph (graphPayloadFrame_trans probeResult.2.2.1 (graphPayloadFrame_trans oracleResult.2 restoreGraph))
    have final := sourceDfsRestore_maintained checked restore
    have allCapture := sourceDfsSnapshot_ownedFrame initial save
    have capturePayload : SnapshotPayloadFrame _ _ := fun address role owned member => allCapture address role owned trivial
    have oraclePayload := sourceLnfPrivateMemory_payloadFrame probeResult.1.core.live (sourceOfflineTarjanRun_memory probeResult.1.core.live oracle)
    have restorePayload := sourceDfsRestore_snapshotPayloadFrame checked restore
    exact ⟨restored.1,restored.2.trans treeBefore,graphFrame,
      ⟨final.core,graphPayloadFrame_registry storage.successors graphFrame,graphPayloadFrame_registry storage.predecessors graphFrame⟩,
      snapshotPayloadFrame_trans capturePayload (snapshotPayloadFrame_trans probeResult.2.1 (snapshotPayloadFrame_trans oraclePayload restorePayload))⟩

inductive SourceCrosscheckInsertionRun (tree children intervals reverse succ pred : Nat) (source target : Int)
    (before : OwnedHeap) : OwnedHeap → SourceCrosscheckOutcome → Prop where
  | check {replayed after : OwnedHeap} {verdict : Bool} {outcome : SourceCrosscheckOutcome}
      (replay : SourceCrosscheckInsertionPrefixRun tree children intervals reverse succ pred source target before replayed verdict)
      (finish : SourceCrosscheckVerdictRun succ source target verdict replayed after outcome) :
      SourceCrosscheckInsertionRun tree children intervals reverse succ pred source target before after outcome

theorem sourceCrosscheckInsertionRun_data {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {source target : Int}
    {outcome : SourceCrosscheckOutcome} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceCrosscheckInsertionRun tree children intervals reverse succ pred source target before after outcome) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      GraphPayloadFrame before after ∧ CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | @check replayed finalState verdict outcome replay finish =>
    obtain ⟨currentReads,currentTree,currentGraph,currentStorage,currentPayload⟩ := sourceCrosscheckInsertionPrefixRun_data storage reads replay
    have memory := sourceCrosscheckVerdictRun_memory currentStorage.core.live finish
    obtain ⟨entries,order,typed⟩ := currentReads.treeTyped
    have graphTail : GraphPayloadFrame replayed after := by
      intro address role owned member
      obtain ⟨object,read⟩ := currentStorage.core.live address role owned
      exact ⟨memory.objects _ _ read,(memory.owners _ _ owned).trans owned.symm⟩
    exact ⟨dfsSnapshotReads_nonSetFrame currentReads (fun address object read nonSet => memory.objects address object read),
      (memory.objects _ _ typed).trans currentTree,graphPayloadFrame_trans currentGraph graphTail,
      sourceCrosscheckVerdictRun_callerStorage currentStorage finish,
      snapshotPayloadFrame_trans currentPayload (sourceLnfPrivateMemory_payloadFrame currentStorage.core.live memory)⟩

theorem sourceCrosscheckInsertionRun_normalVerdict {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {source target : Int}
    (run : SourceCrosscheckInsertionRun tree children intervals reverse succ pred source target before after .returnedNone) :
    ∃ replayed, SourceCrosscheckInsertionPrefixRun tree children intervals reverse succ pred source target before replayed false := by
  cases run with
  | check replay finish => exact ⟨_,by simpa [(sourceCrosscheckVerdictRun_normal_iff finish).mp rfl] using replay⟩

theorem sourceCrosscheckInsertionRun_errorVerdict {before after : OwnedHeap} {tree children intervals reverse succ pred diagnostic : Nat} {source target : Int}
    (run : SourceCrosscheckInsertionRun tree children intervals reverse succ pred source target before after (.falsePositive source target diagnostic)) :
    ∃ replayed, SourceCrosscheckInsertionPrefixRun tree children intervals reverse succ pred source target before replayed true ∧ SourceCrosscheckDiagnosticRun succ replayed diagnostic after := by
  cases run with
  | check replay finish =>
    cases finish with
    | raised message => exact ⟨_,replay,message⟩

theorem sourceJointCallerMemory_insertionCrosscheck {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceCrosscheckInsertionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    SourceJointCallerMemory after layout ∧ SourceLnfStateFrame before after layout.lnf := by
  have result := sourceCrosscheckInsertionRun_data memory.storage reads run
  have frame := result.2.2.2.2
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  have fields := sourceLnfStateMemory_payloadFrame memory.lnf frame
  exact ⟨⟨result.2.2.2.1,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf fields,tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩,fields⟩

end LNF.Reducible.DfsD3
