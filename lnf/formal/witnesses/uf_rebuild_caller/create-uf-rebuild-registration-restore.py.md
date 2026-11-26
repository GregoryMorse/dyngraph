from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfRebuildRegistrationRestore.lean').write_text('''import LNF.Reducible.SourceUfRebuildOwners
import LNF.Reducible.SourceUfCallerRegistrationRestore

/-! Actual rebuild and capture discharge the native shape, ownership and
    enumeration inputs of registration/DSU/shallow-forest/link restoration.
    This is the explicit registration plus DSU phase, not the full caller. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionCapture_lpBeforeType {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners targets.lp = some role)
    (capture : SourceUfInsertionCaptureRun self targets saved before links after) :
    ∃ attrs order, before.heap targets.lp = some (.attributes attrs order) := by
  obtain ⟨object,typed⟩ := live _ _ owned
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have frame := existingObjects_trans (sourceDfsSnapshot_existingFrame dfs)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
        (sourceSnapshotShallowDictionary_existingFrame intCopy))
    have read := sourceUfForest_readField forestRead
    obtain ⟨attrs,order,current⟩ := ufReadAttribute_beforeType read
    have equal := Option.some.inj ((frame _ _ typed).trans typed |>.symm.trans current)
    exact ⟨attrs,order,equal ▸ typed⟩

theorem sourceUfRebuild_sweepReceiverDistinct {before swept : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple : Nat} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners self = some role)
    (sweep : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before swept) :
    lp ≠ self := by
  cases sweep with
  | rebuild evaluated returned unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    have fresh := (sourceUfSweep_returnMemory live returned).2.2.2.1
    obtain ⟨object,typed⟩ := live _ _ owned
    intro same
    rw [← same,fresh] at typed
    cases typed

theorem sourceUfRebuild_registrationOperations_restoreForest
    {before swept rebuilt captured registered changed restored after : OwnedHeap}
    {self successors predecessors token tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {dfs : DfsSnapshotPayload} {x y : Int}
    (storage : CallerGraphStorage before targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : before.owners self = some (.privateStorage token))
    (excluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (dfsReads : DfsSnapshotReads before.heap targets.tree targets.children targets.intervals targets.reverse dfs)
    (sweep : SourceUfRebuildSweepRun self predecessors targets.tree targets.intervals targets.reverse
      targets.parents targets.types targets.lp targets.forest tuple before swept)
    (suffix : SourceUfRebuildCounterSuffixRun self counter targets.counts swept rebuilt)
    (capture : SourceUfInsertionCaptureRun self targets saved rebuilt links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (operations : SourceUfOperationsRun registered changed)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues changed restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = rebuilt.heap targets.forest ∧
      (∀ key item, readSubscript rebuilt.heap (.reference targets.forest) (.integer key) = some (.reference item) →
        sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent rebuilt.heap item ∧
        sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank rebuilt.heap item) := by
  have caller := sourceUfRebuild_sweepCounterSnapshotReads storage owned dfsReads sweep suffix
  have owners := sourceUfRebuild_sweepCounterAuxiliaryOwners storage.core.live sweep suffix
  obtain ⟨attrs,attrOrder,lpTyped⟩ := sourceUfInsertionCapture_lpBeforeType owners.1 owners.2.2.2.1 capture
  have different := sourceUfRebuild_sweepReceiverDistinct storage.core.live owned sweep
  obtain ⟨data,same,reads⟩ := sourceUfRebuild_sweepCounterPayloadReads storage owned dfsReads sweep suffix
  obtain ⟨entries,order,typed,complete,items⟩ := sourceUfRebuild_sweepCounterForestInputs
    ⟨storage.core,storage.successors⟩ storage.predecessors sweep suffix
  have equality := Object.dictionary.inj (Option.some.inj (reads.forest.symm.trans typed))
  have dataComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder := by
    simpa only [equality.1,equality.2] using complete
  have dataItems : ∀ key item, data.forest key = some (.reference item) → ∃ object, rebuilt.heap item = some object := by
    simpa only [equality.1] using items
  have allowed : MaintainedAuxiliaryRole (.privateStorage 0) := .auxiliary (by decide) (by decide)
  have zeroExcluded : ¬ SnapshotPayloadRegion (.privateStorage 0) := by simp [SnapshotPayloadRegion]
  have result := sourceUfCaller_registrationOperations_savedForest
    ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1
    allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2
    reads dataItems capture registration operations dataComplete forestRestore linksRestore
  refine ⟨result.1,?_⟩
  intro key item read
  exact result.2 key item (by simpa only [readSubscript,reads.forest] using read)

end LNF.Reducible.DfsD3
''')
