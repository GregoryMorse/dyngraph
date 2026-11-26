module

public import LNF.Reducible.SourceUfRebuildNormalizedRows
import LNF.Reducible.SourceUfHelperNormalizedRows
import LNF.Reducible.SourceUfDryRejectWholeHelper

public section

/-! Actual normal rebuild derives the ordinary native premises of complete
    restore-helper observations. Both full helper chronologies are retained;
    rejection includes graph cleanup. Equality is to the rebuilt capture
    boundary. Whole caller binding and correction application remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_dryRestoreHelper_observations {before swept rebuilt captured registered inserted probed dryAfter : OwnedHeap}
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
    {childRows intervalRows : List UfSavedRow} {final : OwnedHeap}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows dryAfter final) :
    (readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)) ∧
    (final.heap targets.parents = rebuilt.heap targets.parents ∧
    final.heap targets.types = rebuilt.heap targets.types ∧
    final.heap targets.counts = rebuilt.heap targets.counts ∧
    readAttribute final.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute final.heap (.reference self) "last_size" = some (.integer targets.lastSize) ∧
    readAttribute final.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute final.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute final.heap (.reference self) "loopcounts" = some (.reference targets.counts)) ∧
    ((UfDfsAuxiliaryRestored final.heap targets.tree initialDfs ∧
    final.heap targets.reverse = rebuilt.heap targets.reverse ∧
    final.heap targets.children = rebuilt.heap targets.children ∧
    (∀ key address, readSubscript rebuilt.heap (.reference targets.children) (.integer key) = some (.reference address) → final.heap address = rebuilt.heap address) ∧
    final.heap targets.intervals = rebuilt.heap targets.intervals ∧
    (∀ key address, readSubscript rebuilt.heap (.reference targets.intervals) (.integer key) = some (.reference address) → final.heap address = rebuilt.heap address)) ∧
    final.heap targets.forest = rebuilt.heap targets.forest ∧
    readAttribute final.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, readSubscript rebuilt.heap (.reference targets.forest) (.integer key) = some (.reference item) →
      sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent rebuilt.heap item ∧
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank rebuilt.heap item)) := by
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
  have forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder := by
    simpa only [equality.1,equality.2] using complete
  have observed := sourceUfDryCall_restoreHelper_normalizedRows ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.1 owners.2.2.2.2 reads dataItems capture registration edge dfs dry forestComplete run
  simpa only [readSubscript,reads.children,reads.intervals,reads.forest,same] using observed

theorem sourceUfRebuild_rejectCleanupRestoreHelper_observations {before swept rebuilt captured registered inserted probed dryAfter cleaned : OwnedHeap}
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
    {childRows intervalRows : List UfSavedRow} {final : OwnedHeap}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    (readAttribute final.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute final.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute final.heap (.reference self) "dfs_revint" = some (.reference targets.reverse)) ∧
    (final.heap targets.parents = rebuilt.heap targets.parents ∧
    final.heap targets.types = rebuilt.heap targets.types ∧
    final.heap targets.counts = rebuilt.heap targets.counts ∧
    readAttribute final.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute final.heap (.reference self) "last_size" = some (.integer targets.lastSize) ∧
    readAttribute final.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute final.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute final.heap (.reference self) "loopcounts" = some (.reference targets.counts)) ∧
    ((UfDfsAuxiliaryRestored final.heap targets.tree initialDfs ∧
    final.heap targets.reverse = rebuilt.heap targets.reverse ∧
    final.heap targets.children = rebuilt.heap targets.children ∧
    (∀ key address, readSubscript rebuilt.heap (.reference targets.children) (.integer key) = some (.reference address) → final.heap address = rebuilt.heap address) ∧
    final.heap targets.intervals = rebuilt.heap targets.intervals ∧
    (∀ key address, readSubscript rebuilt.heap (.reference targets.intervals) (.integer key) = some (.reference address) → final.heap address = rebuilt.heap address)) ∧
    final.heap targets.forest = rebuilt.heap targets.forest ∧
    readAttribute final.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, readSubscript rebuilt.heap (.reference targets.forest) (.integer key) = some (.reference item) →
      sourceOfflineDsuParent final.heap item = sourceOfflineDsuParent rebuilt.heap item ∧
      sourceOfflineDsuRank final.heap item = sourceOfflineDsuRank rebuilt.heap item)) := by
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
  have forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder := by
    simpa only [equality.1,equality.2] using complete
  have observed := sourceUfDryReject_restoreHelper_observations ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.1 owners.2.2.2.2 reads dataItems capture registration edge dfs dry cleanup forestComplete run
  simpa only [readSubscript,reads.children,reads.intervals,reads.forest,same] using observed

end LNF.Reducible.DfsD3
