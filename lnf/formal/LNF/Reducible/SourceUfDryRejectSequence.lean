module

public import LNF.Reducible.SourceUfDryRejectChildEntry

public section

/-! Source-ordered interval/reverse restoration after actual rejection cleanup.
    The public result derives saved-row selection and complete key coverage;
    no desired AFTER contents or SourceOuterMemory premise is used. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem sourceUfDryRejectSelected_restoreChild_entryMemory {before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)
    {rows intervalRows : List UfSavedRow} {childState : OwnedHeap}
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows prefixState childState) :
    TreeFieldRegistry childState targets.tree ∧ UfInsertionSavedMemory childState saved ∧
    (∀ address role, captured.owners address = some role → childState.owners address = some role) ∧ childState.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    (∀ row, row ∈ intervalRows → childState.heap row.source = captured.heap row.source) := by
  have current := sourceUfDryReject_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have inputs := sourceUfDryReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have frames := sourceUfDryReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have oldOwners := sourceUfCapture_childRowOwners storage reads capture selection
  have currentOwners : ∀ row, row ∈ rows → prefixState.owners row.row = some (.childList row.key) :=
    fun row member => current.2.2 _ _ (oldOwners row member)
  have history := sourceUfInsertionCapture_history storage capture
  have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := sourceUfOldRowsRestore_entryFrame current.2.1 currentOwners (by intro key token; simp)
    (current.2.2 _ _ targetOwner) (by intro token; simp) restore
  have memory : UfInsertionSavedMemory childState saved := ⟨snapshotSavedMemory_privateFrame inputs.1.dfs frame.1,
    (frame.1 _ _ inputs.1.childRowsOwned).2.trans inputs.1.childRowsOwned,
    (frame.1 _ _ inputs.1.intervalRowsOwned).2.trans inputs.1.intervalRowsOwned⟩
  refine ⟨frame.2.1,memory,?_,(frame.1 _ _ inputs.1.intervalRowsOwned).1.trans frames.2.1,?_⟩
  · intro address role owned
    simpa only [frame.2.2] using current.2.2 address role owned
  · intro row member
    have capturedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := capturedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact (frame.1 _ _ (current.2.2 _ _ owned)).1.trans
      (frames.2.2.2.2.2.1 intervalRows intervalSelection row member)

private theorem sourceUfDryRejectSelected_restoreRows_twoRows {before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState after : OwnedHeap}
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
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState after) :
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) ∧
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have separation := sourceUfInsertionCapture_rowDictionariesSeparate reads capture
  have entry := sourceUfDryReject_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have frames := sourceUfDryReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have childFull := sourceUfDryReject_restorePrefix_childrenNormalized storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childRestore
  have childResult := childFull
  have childMemory := sourceUfDryRejectSelected_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childSelection intervalSelection childRestore
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwners : ∀ row, row ∈ childRows → childState.owners row.row = some (.childList row.key) := by
    exact fun row member => childMemory.2.2.1 _ _ (childOwnersCaptured row member)
  have childDomain := (sourceUfCapture_savedRowsDomain reads capture).1 childRows childSelection
  have childReads : UfOriginalRowsReads childState.heap childRows := by
    intro row member
    have selected := (childSelection row member).1
    have ref : data.childRefs row.key = some (.reference row.row) := by
      simpa only [readSubscript,contents.children] using selected
    exact (childResult.2 row.key row.row ref).trans (childDomain.1 row member)
  have intervalArraysOwned : ∀ row, row ∈ intervalRows → childState.owners row.source = some (.privateStorage 34) := by
    intro row member
    have savedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := savedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact childMemory.2.2.1 _ _ owned
  have interFrames := sourceUfInsertionRestore_interleavedRowsFrame childMemory.1 childReads childOwners
    childMemory.2.1.intervalRowsOwned intervalArraysOwned interleave
  have protectedDictionary := interFrames.2.1.trans childMemory.2.2.2.1
  have protectedArrays : ∀ row, row ∈ intervalRows → interState.heap row.source = captured.heap row.source := by
    intro row member
    exact (interFrames.2.2 row member).trans (childMemory.2.2.2.2 row member)
  obtain ⟨intervalEntries,intervalOrder,intervalAtPrefix⟩ := frames.2.2.2.2.2.2.2
  obtain ⟨live,liveOrder,intervalAtChild⟩ := sourceUfOldRowsRestore_dictionaryType intervalAtPrefix childRestore
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have history := sourceUfInsertionCapture_history storage capture
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have intervalOwnerChild : childState.owners targets.intervals = some .intervalDictionary := by
    exact childMemory.2.2.1 _ _ intervalOwnerCaptured
  have intervalFrame := sourceUfInterleave_foreignFrame childMemory.1 intervalOwnerChild (by simp) (by simp) (by simp) interleave
  have intervalResult := sourceUfInsertionRestore_capturedIntervalRows reads capture intervalSelection protectedDictionary
    protectedArrays (intervalFrame.trans intervalAtChild) separation.2 intervalComplete intervalRestore
  have interOwners := sourceUfInterleave_owners interleave
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)
  have intervalTargetOwner : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using intervalOwnerChild
  have childOwnerCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childOwnerChild : childState.owners targets.children = some .childDictionary := by
    exact childMemory.2.2.1 _ _ childOwnerCaptured
  have childDictionaryFrame := sourceUfInterleave_foreignFrame childMemory.1 childOwnerChild (by simp) (by simp) (by simp) interleave
  have childOwnerInter : interState.owners targets.children = some .childDictionary := by
    simpa only [interOwners] using childOwnerChild
  refine ⟨(sourceUfOldRowsRestore_foreignFrame childOwnerInter intervalOwners (by intro key; simp)
      intervalTargetOwner (by simp) intervalRestore).trans (childDictionaryFrame.trans childResult.1),?_,intervalResult.1,intervalResult.2⟩
  intro key address ref
  have oldRead : readSubscript before.heap (.reference targets.children) (.integer key) = some (.reference address) := by
    simpa only [readSubscript,reads.children] using ref
  obtain ⟨cell,values,reference,owned,array⟩ := storage.core.children.cells _ _ oldRead
  have equal := Value.reference.inj reference
  subst cell
  have capturedOwner := maintainedHistory_oldOwners storage history _ _ owned
  have childOwner : childState.owners address = some (.childList key) := by
    exact childMemory.2.2.1 _ _ capturedOwner
  have interFrame := sourceUfInterleave_foreignFrame childMemory.1 childOwner (by simp) (by simp) (by simp) interleave
  have currentOwner : interState.owners address = some (.childList key) := by
    simpa only [interOwners] using childOwner
  exact (sourceUfOldRowsRestore_foreignFrame currentOwner intervalOwners (by intro node; simp)
    intervalTargetOwner (by simp) intervalRestore).trans (interFrame.trans (childResult.2 key address ref))

private theorem sourceUfDryRejectSelected_restoreRows_sequence {before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)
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
    after.heap targets.reverse = before.heap targets.reverse ∧
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) ∧
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have rowsResult := sourceUfDryRejectSelected_restoreRows_twoRows storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have current := sourceUfDryReject_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have inputs := sourceUfDryReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have childMemory := sourceUfDryRejectSelected_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwnersPrefix : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) := by
    exact fun row member => current.2.2 _ _ (childOwnersCaptured row member)
  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childTargetPrefix : prefixState.owners targets.children = some .childDictionary := by
    exact current.2.2 _ _ childTargetCaptured
  have childFrame := sourceUfOldRowsRestore_entryFrame current.2.1 childOwnersPrefix (by intro key token; simp)
    childTargetPrefix (by intro token; simp) childRestore
  have interFrame := sourceUfInterleave_privateFrame childMemory.1 interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have interMemory := snapshotSavedMemory_privateFrame childMemory.2.1.dfs interFrame
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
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
    intervalTarget (by intro token; simp) intervalRestore
  have rowOwners : ∀ address role, captured.owners address = some role → rowState.owners address = some role := by
    intro address role owned
    simpa only [intervalFrame.2.2,interOwners] using childMemory.2.2.1 address role owned
  have reverseTarget := rowOwners _ _ reverseOwnerCaptured
  have reverseSourceOwner := (intervalFrame.1 _ _ interMemory.reverseOwned).2.trans interMemory.reverseOwned
  have reverseProtectedChild := (childFrame.1 _ _ inputs.1.dfs.reverseOwned).1
  have reverseProtectedInter := (interFrame _ _ childMemory.2.1.dfs.reverseOwned).1
  have reverseProtectedRows := (intervalFrame.1 _ _ interMemory.reverseOwned).1
  have savedReverse : rowState.heap saved.dfs.reverse = some (.dictionary data.dfs.reverse data.dfs.reverseOrder) :=
    reverseProtectedRows.trans (reverseProtectedInter.trans (reverseProtectedChild.trans inputs.2.2.1.dfs.reverse))
  have reverseTyped : ∃ entries order, rowState.heap targets.reverse = some (.dictionary entries order) := by
    cases reverseRestore with
    | restore clear update => exact snapshotDictionaryClear_beforeType clear
  obtain ⟨rowEntries,rowOrder,rowReverse⟩ := reverseTyped
  have different := snapshotReceiver_separate reverseSourceOwner reverseTarget (by intro token; simp)
  have reverseResult := sourceUfShallowRestore_contents rowReverse savedReverse different reverseRestore
  have foreign := sourceUfShallowRestore_roleFrame reverseTarget reverseRestore
  have childOwner : rowState.owners targets.children = some .childDictionary := by
    exact rowOwners _ _ childTargetCaptured
  have intervalOwner : rowState.owners targets.intervals = some .intervalDictionary := by
    exact rowOwners _ _ intervalOwnerCaptured
  refine ⟨reverseResult.trans reads.dfs.reverseData.symm,
    (foreign _ _ childOwner (by simp)).trans rowsResult.1,?_,
    (foreign _ _ intervalOwner (by simp)).trans rowsResult.2.2.1,?_⟩
  · intro key address ref
    have oldRead : readSubscript before.heap (.reference targets.children) (.integer key) = some (.reference address) := by
      simpa only [readSubscript,reads.children] using ref
    obtain ⟨cell,values,reference,owned,array⟩ := storage.core.children.cells _ _ oldRead
    have equal := Value.reference.inj reference
    subst cell
    have capturedOwner := maintainedHistory_oldOwners storage history _ _ owned
    have currentOwner : rowState.owners address = some (.childList key) := by
      exact rowOwners _ _ capturedOwner
    exact (foreign _ _ currentOwner (by simp)).trans (rowsResult.2.1 key address ref)
  · intro key address ref
    have oldRead : readSubscript before.heap (.reference targets.intervals) (.integer key) = some (.reference address) := by
      simpa only [readSubscript,reads.intervals] using ref
    obtain ⟨cell,reference,owned⟩ := clock.cellsOwned _ _ oldRead
    have equal := Value.reference.inj reference
    subst cell
    have capturedOwner := maintainedHistory_oldOwners storage history _ _ owned
    have currentOwner : rowState.owners address = some (.intervalList key) := by
      exact rowOwners _ _ capturedOwner
    exact (foreign _ _ currentOwner (by simp)).trans (rowsResult.2.2.2 key address ref)

private theorem sourceUfDryRejectSelected_restoreChild_auxiliaryInputs {before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)
    {childRows : List UfSavedRow} {childState : OwnedHeap}
    (selection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState) :
    UfDfsAuxiliaryContents childState.heap saved.dfs data.dfs := by
  have current := sourceUfDryReject_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have inputs := sourceUfDryReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have history := sourceUfInsertionCapture_history storage capture
  have capturedRows := sourceUfCapture_childRowOwners storage reads capture selection
  have rowOwners : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) :=
    fun row member => current.2.2 _ _ (capturedRows row member)
  have targetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := (sourceUfOldRowsRestore_entryFrame current.2.1 rowOwners (by intro key token; simp)
    (current.2.2 _ _ targetCaptured) (by intro token; simp) childRestore).1
  have saved := snapshotContents_privateFrame inputs.1.dfs inputs.2.2.1.dfs frame
  exact ⟨saved.parents,saved.roots,saved.level⟩

private theorem sourceUfDryRejectSelected_restoreRows_dfsFields {before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)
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
  have allRows := sourceUfDryRejectSelected_restoreRows_sequence storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have auxInputs := sourceUfDryRejectSelected_restoreChild_auxiliaryInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childSelection childRestore
  have childMemory := sourceUfDryRejectSelected_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childSelection intervalSelection childRestore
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

theorem sourceUfDryReject_restoreInterval_dfsFields {before captured registered inserted probed dryAfter cleaned prefixState : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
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
  have frames := sourceUfDryReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have intervalNormalized := sourceUfDryReject_interleave_intervalNormalization storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childRestore interleave intervalRestore
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have childNormalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 childRestore
  have childOrder : data.childOrder = data.dfs.childOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
  have intervalOrder : data.intervalOrder = data.dfs.intervalOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.intervals.symm.trans reads.dfs.intervalData.typed))).2
  have childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.childKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.childrenData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.children] using empty
  have intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder := by
    intro key nonempty
    rw [intervalOrder]
    apply reads.dfs.intervalKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.intervalData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.intervals] using empty
  exact sourceUfDryRejectSelected_restoreRows_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun childNormalized.2 intervalNormalized.2 childComplete intervalComplete childNormalized.1 interleave intervalNormalized.1 reverseRestore

end LNF.Reducible.DfsD3
