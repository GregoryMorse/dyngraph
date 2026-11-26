module

public import LNF.Reducible.SourceLnfStateConstructor

public section

/-! The caller payload frame is derived through complete actual binder,
    crosscheck and diagnostic operations. Applicability to LNF objects follows
    their actual constructor roles; no arbitrary disjointness/after certificate.
    Existing logical native/sort/explicit-error qualifications remain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfPrivateMemory_payloadFrame {before after : OwnedHeap}
    (live : StorageLive before) (memory : SourceOfflinePrivateMemory before after) : SnapshotPayloadFrame before after := by
  intro address role owned member
  obtain ⟨object,typed⟩ := live address role owned
  exact ⟨memory.objects _ _ typed,(memory.owners _ _ owned).trans owned.symm⟩

theorem sourceBindDeletionReject_payloadFrame {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse graph : Nat}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse graph capture.pred)
    (run : SourceBindDeletionRejectRun capture args children reverse graph before after) : SnapshotPayloadFrame before after := by
  cases run with
  | rethrow prepare probe movedBinding callback restore =>
    cases prepare with
    | skipped classify notTree =>
      have impossible := sourceLnfDeletionRejectRun_moved callback
      simp [sourceLnfMovedArgument] at movedBinding
      exact False.elim (impossible movedBinding)
    | captured classify subtree save =>
      have initial := callerGraphStorage_successors storage
      have f1 := sourceDeletionSubtree_snapshotFrame initial subtree
      have g1 := sourceDeletionSubtree_graphFrame initial subtree
      have moved := maintainedHistory_projection initial (sourceDeletionSubtree_history subtree)
      have movedCaller : CallerGraphStorage _ capture.tree children capture.overlay.intervals reverse graph capture.pred :=
        ⟨moved.core,graphPayloadFrame_registry storage.successors g1,graphPayloadFrame_registry storage.predecessors g1⟩
      have allCapture := sourceDfsSnapshot_ownedFrame moved save
      have f2 : SnapshotPayloadFrame _ _ := fun address role owned member => allCapture address role owned trivial
      have captured := sourceDfsSnapshot_maintained moved save
      have childField := sourcePrimitiveHistory_succField moved (sourceDfsSnapshot_childField save) (sourceDfsSnapshot_history moved save)
      have f3 := sourceDeletionWhole_snapshotFrame captured childField probe
      have probed := deletionEffect_storage captured (sourceDeletionWhole_effect captured probe)
      have g2 := sourceDfsSnapshot_graphFrame moved save
      have g3 := sourceDeletionWhole_graphFrame captured childField probe
      have graphFrame := graphPayloadFrame_trans g2 g3
      have probedCaller : CallerGraphStorage _ capture.tree children capture.overlay.intervals reverse graph capture.pred :=
        ⟨probed.core,graphPayloadFrame_registry movedCaller.successors graphFrame,graphPayloadFrame_registry movedCaller.predecessors graphFrame⟩
      have allCallback := sourceLnfDeletionReject_ownedFrame probed.core.live callback
      have f4 : SnapshotPayloadFrame _ _ := fun address role owned member => allCallback address role owned trivial
      have rejected := callerGraphStorage_successors (sourceLnfDeletionReject_callerStorage probedCaller callback).1
      cases restore with
      | restored actual =>
        have f5 := snapshotPayloadFrame_private (sourceDfsRestore_privateFrame rejected actual)
        exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans f3 (snapshotPayloadFrame_trans f4 f5)))

theorem sourceRedSeqRejectionPrefixRun_payloadFrame {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceRedSeqRejectionPrefixRun capture args children reverse succ before after) : SnapshotPayloadFrame before after := by
  cases run with
  | reject remove binder reinsert =>
    have f1 := sourceCallerEdgeRun_snapshotFrame storage remove
    have deleted := sourceCallerEdgeRun_storage storage remove
    have f2 := sourceBindDeletionReject_payloadFrame deleted binder
    have current := (sourceBindDeletionReject_originalData deleted (sourceCallerEdgeRun_dfsReads reads remove) binder).2.2.2
    have f3 := sourceCallerEdgeRun_snapshotFrame current reinsert
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 f3)

theorem sourceCrosscheckDeletionPrefixRun_payloadFrame {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {source target : Int} {verdict : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCrosscheckDeletionPrefixRun tree children intervals reverse succ pred source target before after verdict) : SnapshotPayloadFrame before after := by
  cases run with
  | @replay capturedState deletedState probedState checkedState restoredState afterState verdict snapshot tuple childTemporary intervalTemporary save remove probe oracle restore reinsert =>
    have initial := callerGraphStorage_successors storage
    have allCapture := sourceDfsSnapshot_ownedFrame initial save
    have f1 : SnapshotPayloadFrame _ _ := fun address role owned member => allCapture address role owned trivial
    have captured := sourceDfsSnapshot_maintained initial save
    have g1 := sourceDfsSnapshot_graphFrame initial save
    have capturedCaller : CallerGraphStorage _ tree children intervals reverse succ pred :=
      ⟨captured.core,graphPayloadFrame_registry storage.successors g1,graphPayloadFrame_registry storage.predecessors g1⟩
    have f2 := sourceCallerEdgeRun_snapshotFrame capturedCaller remove
    have deletedCaller := sourceCallerEdgeRun_storage capturedCaller remove
    have deleted := callerGraphStorage_successors deletedCaller
    have childField : readAttribute deletedState.heap (.reference tree) "succ" = some (.reference children) := by
      have child := sourcePrimitiveHistory_succField initial (sourceDfsSnapshot_childField save) (sourceDfsSnapshot_history initial save)
      obtain ⟨entries,order,typed⟩ := captured.core.fields.attributes
      have frame := sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial
      simpa only [readAttribute,frame] using child
    have f3 := sourceDeletionWhole_snapshotFrame deleted childField probe
    have g3 := sourceDeletionWhole_graphFrame deleted childField probe
    have probed := deletionEffect_storage deleted (sourceDeletionWhole_effect deleted probe)
    have probedCaller : CallerGraphStorage _ tree children intervals reverse succ pred :=
      ⟨probed.core,graphPayloadFrame_registry deletedCaller.successors g3,graphPayloadFrame_registry deletedCaller.predecessors g3⟩
    have f4 := sourceLnfPrivateMemory_payloadFrame probed.core.live (sourceOfflineTarjanRun_memory probed.core.live oracle)
    have checkedCaller := (sourceOfflineTarjanRun_callerStorage probedCaller oracle).1
    have checked := callerGraphStorage_successors checkedCaller
    have f5 := snapshotPayloadFrame_private (sourceDfsRestore_privateFrame checked restore)
    have restored := sourceDfsRestore_maintained checked restore
    have g5 := sourceDfsRestore_graphFrame checked restore
    have restoredCaller : CallerGraphStorage _ tree children intervals reverse succ pred :=
      ⟨restored.core,graphPayloadFrame_registry checkedCaller.successors g5,graphPayloadFrame_registry checkedCaller.predecessors g5⟩
    have f6 := sourceCallerEdgeRun_snapshotFrame restoredCaller reinsert
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans f3
      (snapshotPayloadFrame_trans f4 (snapshotPayloadFrame_trans f5 f6))))

theorem sourceCrosscheckDeletionRun_payloadFrame {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {source target : Int} {outcome : SourceCrosscheckOutcome} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceCrosscheckDeletionRun tree children intervals reverse succ pred source target before after outcome) : SnapshotPayloadFrame before after := by
  cases run with
  | check replay finish =>
    have f1 := sourceCrosscheckDeletionPrefixRun_payloadFrame storage replay
    have current := (sourceCrosscheckDeletionPrefixRun_data storage reads replay).2.2.2.2.2
    have f2 := sourceLnfPrivateMemory_payloadFrame current.core.live (sourceCrosscheckVerdictRun_memory current.core.live finish)
    exact snapshotPayloadFrame_trans f1 f2

theorem sourceRedSeqDeletionRejectRun_payloadFrame {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat} {outcome : SourceRedSeqRejectionOutcome} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceRedSeqDeletionRejectRun capture args children reverse succ before after outcome) : SnapshotPayloadFrame before after := by
  cases run with
  | caught binder crosscheck =>
    have f1 := sourceRedSeqRejectionPrefixRun_payloadFrame storage reads binder
    have current := sourceRedSeqRejectionPrefixRun_data storage reads binder
    have f2 := sourceCrosscheckDeletionRun_payloadFrame current.2.2.2.2.2 current.1 crosscheck
    exact snapshotPayloadFrame_trans f1 f2

theorem sourceRedSeqDeletionRejectRun_lnfFields {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat} {outcome : SourceRedSeqRejectionOutcome}
    {data : DfsSnapshotPayload} {layout : SourceLnfStateLayout}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (memory : SourceLnfStateMemory before layout)
    (run : SourceRedSeqDeletionRejectRun capture args children reverse succ before after outcome) :
    SourceLnfStateFrame before after layout ∧ SourceLnfStateMemory after layout := by
  have frame := sourceLnfStateMemory_payloadFrame memory (sourceRedSeqDeletionRejectRun_payloadFrame storage reads run)
  exact ⟨frame,sourceLnfStateMemory_afterFrame memory frame⟩

end LNF.Reducible.DfsD3
