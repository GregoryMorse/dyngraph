import LNF.Reducible.SourceUfForeignHelperForest
import LNF.Reducible.SourceUfDfsFields

/-! Derive pred/root/enabled-level restoration from protected native snapshot
    contents and actual interleaving. Compose interval/reverse frames and exact
    original row restoration; no desired AFTER premises or SourceOuterMemory. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreRows_dfsFields {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    UfDfsAuxiliaryRestored afterReverse.heap targets.tree data.dfs ∧
    afterReverse.heap targets.reverse = before.heap targets.reverse ∧
    afterReverse.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → afterReverse.heap address = before.heap address) ∧
    afterReverse.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → afterReverse.heap address = before.heap address) := by
  have allRows := sourceUfForeignFallbackReject_restoreRows_sequence storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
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
  have protectedContents := snapshotContents_privateFrame inputs.1.dfs inputs.2.2.1.dfs childMemory.2.2.2.1
  have auxInputs : UfDfsAuxiliaryContents childState.heap saved.dfs data.dfs :=
    ⟨protectedContents.parents,protectedContents.roots,protectedContents.level⟩
  have auxiliary := sourceUfInterleave_contents childMemory.1 childMemory.2.1.dfs auxInputs interleave
  have reverseOwner : interState.owners targets.reverse = some .reverseDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ reverseOwnerCaptured
  exact ⟨sourceUfAuxiliary_tailFrame interRegistry auxiliary intervalOwners intervalTarget reverseOwner
    intervalNormalized.1 reverseRestore,allRows⟩

end LNF.Reducible.DfsD3
