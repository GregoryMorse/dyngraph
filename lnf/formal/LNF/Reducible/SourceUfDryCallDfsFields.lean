module

public import LNF.Reducible.SourceUfDryCallRestoreSequence
public import LNF.Reducible.SourceUfDfsFields

public section

/-! All six DFS field observations through the actual UF caller probe and
    source-ordered restore segment, including enabled level dictionaries. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryCall_restoreChild_auxiliaryInputs {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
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
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows : List UfSavedRow} {childState : OwnedHeap}
    (selection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState) :
    UfDfsAuxiliaryContents childState.heap saved.dfs data.dfs := by
  have current := sourceUfDryCall_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have inputs := sourceUfDryCall_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have history := sourceUfInsertionCapture_history storage capture
  have capturedRows := sourceUfCapture_childRowOwners storage reads capture selection
  have rowOwners : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) :=
    fun row member => current.2.2 _ _ (capturedRows row member)
  have targetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := (sourceUfOldRowsRestore_entryFrame current.2.1 rowOwners (by intro key token; simp)
    (current.2.2 _ _ targetCaptured) (by intro token; simp) childRestore).1
  have saved := snapshotContents_privateFrame inputs.1.dfs inputs.2.2.1.dfs frame
  exact ⟨saved.parents,saved.roots,saved.level⟩

theorem sourceUfDryCall_restoreRows_dfsFields {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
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
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    UfDfsAuxiliaryRestored after.heap targets.tree data.dfs ∧
    after.heap targets.reverse = before.heap targets.reverse ∧
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) ∧
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have allRows := sourceUfDryCall_restoreRows_sequence storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have auxInputs := sourceUfDryCall_restoreChild_auxiliaryInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection childRestore
  have childMemory := sourceUfDryCall_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection intervalSelection childRestore
  have auxiliary := sourceUfInterleave_contents childMemory.1 childMemory.2.1.dfs auxInputs interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have capturedRowOwners := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have rowOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (capturedRowOwners row member)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have history := sourceUfInsertionCapture_history storage capture
  have intervalCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalOwner : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ intervalCaptured
  have reverseOwner : interState.owners targets.reverse = some .reverseDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ reverseCaptured
  exact ⟨sourceUfAuxiliary_tailFrame interRegistry auxiliary rowOwners intervalOwner reverseOwner intervalRestore reverseRestore,
    allRows⟩

end LNF.Reducible.DfsD3
