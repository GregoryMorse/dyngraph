import LNF.Reducible.SourceUfForeignChildEntry

/-! Original child and interval dictionaries and every original referenced
    array are restored through the actual interleaved two-row blocks after
    failed fallback. Actual selections, values, key coverage and runtime types
    are derived; reverse/forest/loop suffixes remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreInterval_originalRows {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources allsources stack visited intervals reverse parents types lp forest : Nat}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    {count cost : Int}
    (_fallbackRead : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {childRows intervalRows : List UfSavedRow} {childState interState restored : OwnedHeap}
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored) :
    restored.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → restored.heap address = before.heap address) ∧
    restored.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → restored.heap address = before.heap address) := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have frames := sourceUfForeignFallbackReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have inputs := sourceUfForeignFallbackReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have childNormalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 childRestore
  have childSelection := childNormalized.2
  have childMemory := sourceUfForeignFallbackReject_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore
  have childResult := sourceUfForeignFallbackReject_restoreChild_originalRows storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.children childRows →
      childState.owners row.row = some (.childList row.key) :=
    fun row member => childMemory.2.2.1 _ _ (childOwnersCaptured row member)
  have childDomain := (sourceUfCapture_savedRowsDomain reads capture).1 _ childSelection
  have childReads : UfOriginalRowsReads childState.heap (ufNormalizeSavedRows data.dfs.children childRows) := by
    intro row member
    have selected := (childSelection row member).1
    have ref : data.childRefs row.key = some (.reference row.row) := by
      simpa only [readSubscript,contents.children] using selected
    exact (childResult.2 row.key row.row ref).trans (childDomain.1 row member)
  have savedIntervalOwner := childMemory.2.1.dfs.intervalsOwned
  have savedIntervalChild := (childMemory.2.2.2.1 _ _ inputs.1.dfs.intervalsOwned).1.trans frames.2.2.2.1
  have savedIntervalInter := sourceUfInterleave_foreignFrame childMemory.1 savedIntervalOwner
    (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) interleave
  have oldIntervalInter := sourceUfInterleave_foreignFrame childMemory.1 childMemory.2.1.intervalRowsOwned
    (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) interleave
  have protectedDictionary := oldIntervalInter.trans childMemory.2.2.2.2.1
  have intervalNormalized := sourceUfOldRowsRestoreRun_normalized contents.intervals contents.dfs.intervals
    protectedDictionary (savedIntervalInter.trans savedIntervalChild) intervalRestore
  have intervalSelection := intervalNormalized.2
  have intervalArraysOwned : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      childState.owners row.source = some (.privateStorage 34) := by
    intro row member
    have savedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := savedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact childMemory.2.2.1 _ _ owned
  have interFrames := sourceUfInsertionRestore_interleavedRowsFrame childMemory.1 childReads childOwners
    childMemory.2.1.intervalRowsOwned intervalArraysOwned interleave
  have protectedArrays : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      interState.heap row.source = captured.heap row.source := by
    intro row member
    exact (interFrames.2.2 row member).trans
      (childMemory.2.2.2.2.2 _ intervalSelection row member)
  have intervalOrder : data.intervalOrder = data.dfs.intervalOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.intervals.symm.trans reads.dfs.intervalData.typed))).2
  have intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder := by
    intro key nonempty
    rw [intervalOrder]
    apply reads.dfs.intervalKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.intervalData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.intervals] using empty
  obtain ⟨live,liveOrder,intervalTyped⟩ := sourceUfOldRowsRestore_entryDictionary intervalRestore
  have intervalResult := sourceUfInsertionRestore_capturedIntervalRows reads capture intervalSelection protectedDictionary
    protectedArrays intervalTyped (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).2
    intervalComplete intervalNormalized.1
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have history := sourceUfInsertionCapture_history storage capture
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have intervalOwnerChild := childMemory.2.2.1 _ _ intervalOwnerCaptured
  have interOwners := sourceUfInterleave_owners interleave
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      interState.owners row.row = some (.intervalList row.key) := by
    exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)
  have intervalTargetOwner : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using intervalOwnerChild
  have childOwnerCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childOwnerChild := childMemory.2.2.1 _ _ childOwnerCaptured
  have childDictionaryFrame := sourceUfInterleave_foreignFrame childMemory.1 childOwnerChild
    (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) interleave
  have childOwnerInter : interState.owners targets.children = some .childDictionary := by
    simpa only [interOwners] using childOwnerChild
  refine ⟨(sourceUfOldRowsRestore_foreignFrame childOwnerInter intervalOwners (by intro key; simp)
      intervalTargetOwner (by simp) intervalNormalized.1).trans (childDictionaryFrame.trans childResult.1),?_,intervalResult.1,intervalResult.2⟩
  intro key address ref
  have oldRead : readSubscript before.heap (.reference targets.children) (.integer key) = some (.reference address) := by
    simpa only [readSubscript,reads.children] using ref
  obtain ⟨cell,values,reference,owned,typed⟩ := storage.core.children.cells _ _ oldRead
  have equal := Value.reference.inj reference
  subst cell
  have childOwner := childMemory.2.2.1 _ _ (maintainedHistory_oldOwners storage history _ _ owned)
  have interFrame := sourceUfInterleave_foreignFrame childMemory.1 childOwner (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) (by simp [restoreTemporaryRole]) interleave
  have currentOwner : interState.owners address = some (.childList key) := by
    simpa only [interOwners] using childOwner
  exact (sourceUfOldRowsRestore_foreignFrame currentOwner intervalOwners (by intro node; simp)
    intervalTargetOwner (by simp) intervalNormalized.1).trans (interFrame.trans (childResult.2 key address ref))

end LNF.Reducible.DfsD3
