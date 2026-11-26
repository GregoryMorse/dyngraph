import LNF.Reducible.SourceUfForeignHelperSequence

/-! Native reverse-endpoint memory for the indispensable forest/link/loop
    composition. Original tree registry, saved payload ownership, old owners and
    private frames are derived from actual restore blocks, not supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreRows_entryMemory {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored)
    {afterReverse : OwnedHeap}
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse) :
    TreeFieldRegistry afterReverse targets.tree ∧
    UfInsertionSavedMemory afterReverse saved ∧
    (∀ address role, captured.owners address = some role → afterReverse.owners address = some role) ∧
    PrivateStorageFrame after afterReverse := by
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
  have history := sourceUfInsertionCapture_history storage capture
  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have interFrame := sourceUfInterleave_privateFrame childMemory.1 interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have interMemory := snapshotSavedMemory_privateFrame childMemory.2.1.dfs interFrame
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ (ufNormalizeSavedRows data.dfs.intervals intervalRows) → interState.owners row.row = some (.intervalList row.key) := by
    exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseOwnerCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalTarget : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ intervalOwnerCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalOwners (by intro key token; simp)
    intervalTarget (by intro token; simp) intervalNormalized.1
  have rowOwners : ∀ address role, captured.owners address = some role → restored.owners address = some role := by
    intro address role owned
    simpa only [intervalFrame.2.2,interOwners] using childMemory.2.2.1 address role owned
  have reverseTarget := rowOwners _ _ reverseOwnerCaptured
  have reverseFrame := sourceShallowRestore_privateFrame reverseTarget (by intro token; simp) reverseRestore
  have suffixFrame := privateStorageFrame_trans interFrame (privateStorageFrame_trans intervalFrame.1 reverseFrame)
  have savedMemory : UfInsertionSavedMemory afterReverse saved :=
    ⟨snapshotSavedMemory_privateFrame childMemory.2.1.dfs suffixFrame,
      (suffixFrame _ _ childMemory.2.1.childRowsOwned).2.trans childMemory.2.1.childRowsOwned,
      (suffixFrame _ _ childMemory.2.1.intervalRowsOwned).2.trans childMemory.2.1.intervalRowsOwned⟩
  have frame := privateStorageFrame_trans childMemory.2.2.2.1 suffixFrame
  have owners : ∀ address role, captured.owners address = some role → afterReverse.owners address = some role := by
    intro address role owned
    simpa only [sourceUfShallowRestore_owners reverseRestore] using rowOwners address role owned
  obtain ⟨entries,order,typed⟩ := intervalFrame.2.1.attributes
  have heapFrame := sourceShallowRestore_attributeFrame typed reverseRestore
  have registry : TreeFieldRegistry afterReverse targets.tree := by
    have framed := treeFieldRegistry_heapFrame intervalFrame.2.1 heapFrame
    have stateEqual : (⟨afterReverse.heap, restored.owners⟩ : OwnedHeap) = afterReverse := by
      have eq := sourceUfShallowRestore_owners reverseRestore
      cases afterReverse
      simp_all only
    exact stateEqual ▸ framed
  exact ⟨registry,savedMemory,owners,frame⟩

theorem sourceUfForeignFallbackReject_restoreDfs_forestInputs {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored)
    {afterReverse : OwnedHeap}
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse) :
    afterReverse.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    afterReverse.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents afterReverse.heap links ∧
    afterReverse.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory afterReverse saved links := by
  have memory := sourceUfForeignFallbackReject_restoreRows_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
  have inputs := sourceUfForeignFallbackReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have frame := memory.2.2.2
  have prefixMemory := inputs.2.1
  refine ⟨(frame _ 30 prefixMemory.forest).1.trans inputs.2.2.1.forest,
    (frame _ 90 prefixMemory.linksOwned).1.trans inputs.2.2.2.2.2.1,?_,
    (frame _ 92 prefixMemory.tuple).1.trans inputs.2.2.2.2.1,
    ufInsertionOuterSavedMemory_privateFrame prefixMemory frame⟩
  intro link member
  exact (frame _ 91 (prefixMemory.rows link member)).1.trans (inputs.2.2.2.2.2.2.1 link member)

end LNF.Reducible.DfsD3
