module

public import LNF.Reducible.SourceUfRebuildCallerRows

public section

/-! Actual rebuild/capture discharges all native payload and owner inputs.
    Actual old-row restore enumerations are normalized to captured DFS values;
    no row selection or order completeness certificate is assumed. Each root
    covers the named row restore immediately after the actual restore prefix.
    Transport through the full caller restore chronology remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_dryRestorePrefix_childrenNormalized {before swept rebuilt captured registered inserted probed dryAfter after : OwnedHeap}
    {self successors predecessors token tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {initialDfs : DfsSnapshotPayload} {x y : Int}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after restored) :
    restored.heap targets.children = rebuilt.heap targets.children ∧
      (∀ key address, readSubscript rebuilt.heap (.reference targets.children) (.integer key) = some (.reference address) →
        restored.heap address = rebuilt.heap address) := by
  have caller := sourceUfRebuild_sweepCounterSnapshotReads storage owned dfsReads sweep suffix
  have owners := sourceUfRebuild_sweepCounterAuxiliaryOwners storage.core.live sweep suffix
  obtain ⟨attrs,attrOrder,lpTyped⟩ := sourceUfInsertionCapture_lpBeforeType owners.1 owners.2.2.2.1 capture
  have different := sourceUfRebuild_sweepReceiverDistinct storage.core.live owned sweep
  obtain ⟨data,same,reads⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned dfsReads sweep suffix
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs
    ⟨storage.core,storage.successors⟩ storage.predecessors sweep suffix
  have equality := Object.dictionary.inj (Option.some.inj (reads.forest.symm.trans typed))
  have dataItems : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    simpa only [equality.1] using items
  have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
  have zeroExcluded : ¬ SnapshotPayloadRegion (.privateStorage 0) := by simp [SnapshotPayloadRegion]
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry prefixRun
  have domains := sourceUfDryCall_restorePrefix_rowsDomain ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have domain := domains.1 (ufNormalizeSavedRows data.dfs.children rows) normalized.2
  have childOrder : data.childOrder = data.dfs.childOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
  have complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.childKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.childrenData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.children] using empty
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.1
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.1.trans contents.children) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).1 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  refine ⟨restoredRows.1.trans reads.children.symm,?_⟩
  intro key address lookup
  exact restoredRows.2.2 key address (by simpa only [readSubscript,reads.children] using lookup)


theorem sourceUfRebuild_dryRestorePrefix_intervalsNormalized {before swept rebuilt captured registered inserted probed dryAfter after : OwnedHeap}
    {self successors predecessors token tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {initialDfs : DfsSnapshotPayload} {x y : Int}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows after restored) :
    restored.heap targets.intervals = rebuilt.heap targets.intervals ∧
      (∀ key address, readSubscript rebuilt.heap (.reference targets.intervals) (.integer key) = some (.reference address) →
        restored.heap address = rebuilt.heap address) := by
  have caller := sourceUfRebuild_sweepCounterSnapshotReads storage owned dfsReads sweep suffix
  have owners := sourceUfRebuild_sweepCounterAuxiliaryOwners storage.core.live sweep suffix
  obtain ⟨attrs,attrOrder,lpTyped⟩ := sourceUfInsertionCapture_lpBeforeType owners.1 owners.2.2.2.1 capture
  have different := sourceUfRebuild_sweepReceiverDistinct storage.core.live owned sweep
  obtain ⟨data,same,reads⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned dfsReads sweep suffix
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs
    ⟨storage.core,storage.successors⟩ storage.predecessors sweep suffix
  have equality := Object.dictionary.inj (Option.some.inj (reads.forest.symm.trans typed))
  have dataItems : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    simpa only [equality.1] using items
  have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
  have zeroExcluded : ¬ SnapshotPayloadRegion (.privateStorage 0) := by simp [SnapshotPayloadRegion]
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry prefixRun
  have domains := sourceUfDryCall_restorePrefix_rowsDomain ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.intervals contents.dfs.intervals
    frames.2.1 frames.2.2.2.1 restore
  have domain := domains.2 (ufNormalizeSavedRows data.dfs.intervals rows) normalized.2
  have childOrder : data.intervalOrder = data.dfs.intervalOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.intervals.symm.trans reads.dfs.intervalData.typed))).2
  have complete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.intervalKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.intervalData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.intervals] using empty
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.2
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.2.1.trans contents.intervals) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).2 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  refine ⟨restoredRows.1.trans reads.intervals.symm,?_⟩
  intro key address lookup
  exact restoredRows.2.2 key address (by simpa only [readSubscript,reads.intervals] using lookup)


theorem sourceUfRebuild_rejectCleanupRestorePrefix_childrenNormalized {before swept rebuilt captured registered inserted probed dryAfter cleaned after : OwnedHeap}
    {self successors predecessors token tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {initialDfs : DfsSnapshotPayload} {x y : Int}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after restored) :
    restored.heap targets.children = rebuilt.heap targets.children ∧
      (∀ key address, readSubscript rebuilt.heap (.reference targets.children) (.integer key) = some (.reference address) →
        restored.heap address = rebuilt.heap address) := by
  have caller := sourceUfRebuild_sweepCounterSnapshotReads storage owned dfsReads sweep suffix
  have owners := sourceUfRebuild_sweepCounterAuxiliaryOwners storage.core.live sweep suffix
  obtain ⟨attrs,attrOrder,lpTyped⟩ := sourceUfInsertionCapture_lpBeforeType owners.1 owners.2.2.2.1 capture
  have different := sourceUfRebuild_sweepReceiverDistinct storage.core.live owned sweep
  obtain ⟨data,same,reads⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned dfsReads sweep suffix
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs
    ⟨storage.core,storage.successors⟩ storage.predecessors sweep suffix
  have equality := Object.dictionary.inj (Option.some.inj (reads.forest.symm.trans typed))
  have dataItems : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    simpa only [equality.1] using items
  have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
  have zeroExcluded : ¬ SnapshotPayloadRegion (.privateStorage 0) := by simp [SnapshotPayloadRegion]
  have frames := sourceUfDryReject_restorePrefix_savedRowFrames ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry cleanup prefixRun
  have domains := sourceUfDryReject_restorePrefix_rowsDomain ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry cleanup prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have domain := domains.1 (ufNormalizeSavedRows data.dfs.children rows) normalized.2
  have childOrder : data.childOrder = data.dfs.childOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
  have complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.childKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.childrenData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.children] using empty
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.1
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.1.trans contents.children) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).1 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  refine ⟨restoredRows.1.trans reads.children.symm,?_⟩
  intro key address lookup
  exact restoredRows.2.2 key address (by simpa only [readSubscript,reads.children] using lookup)


theorem sourceUfRebuild_rejectCleanupRestorePrefix_intervalsNormalized {before swept rebuilt captured registered inserted probed dryAfter cleaned after : OwnedHeap}
    {self successors predecessors token tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {initialDfs : DfsSnapshotPayload} {x y : Int}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse initialDfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows after restored) :
    restored.heap targets.intervals = rebuilt.heap targets.intervals ∧
      (∀ key address, readSubscript rebuilt.heap (.reference targets.intervals) (.integer key) = some (.reference address) →
        restored.heap address = rebuilt.heap address) := by
  have caller := sourceUfRebuild_sweepCounterSnapshotReads storage owned dfsReads sweep suffix
  have owners := sourceUfRebuild_sweepCounterAuxiliaryOwners storage.core.live sweep suffix
  obtain ⟨attrs,attrOrder,lpTyped⟩ := sourceUfInsertionCapture_lpBeforeType owners.1 owners.2.2.2.1 capture
  have different := sourceUfRebuild_sweepReceiverDistinct storage.core.live owned sweep
  obtain ⟨data,same,reads⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned dfsReads sweep suffix
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs
    ⟨storage.core,storage.successors⟩ storage.predecessors sweep suffix
  have equality := Object.dictionary.inj (Option.some.inj (reads.forest.symm.trans typed))
  have dataItems : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    simpa only [equality.1] using items
  have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
  have zeroExcluded : ¬ SnapshotPayloadRegion (.privateStorage 0) := by simp [SnapshotPayloadRegion]
  have frames := sourceUfDryReject_restorePrefix_savedRowFrames ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry cleanup prefixRun
  have domains := sourceUfDryReject_restorePrefix_rowsDomain ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems capture registration edge dfs dry cleanup prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.intervals contents.dfs.intervals
    frames.2.1 frames.2.2.2.1 restore
  have domain := domains.2 (ufNormalizeSavedRows data.dfs.intervals rows) normalized.2
  have childOrder : data.intervalOrder = data.dfs.intervalOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.intervals.symm.trans reads.dfs.intervalData.typed))).2
  have complete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.intervalKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.intervalData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.intervals] using empty
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.2
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.2.1.trans contents.intervals) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).2 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  refine ⟨restoredRows.1.trans reads.intervals.symm,?_⟩
  intro key address lookup
  exact restoredRows.2.2 key address (by simpa only [readSubscript,reads.intervals] using lookup)


end LNF.Reducible.DfsD3
