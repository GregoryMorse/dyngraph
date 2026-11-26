import LNF.Reducible.SourceUfFallbackAttributeFrame
import LNF.Reducible.SourceUfHeaderSequenceMemory

/-! Original lp/forest receiver and tuple fields at the actual early-header rejection
    reverse endpoint, derived through native caller history and attribute frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfHeaderReject_restoreDfs_forestReceiver {before captured registered inserted probed cleaned after : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred probed cleaned)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {childRows intervalRows : List UfSavedRow} {childState interState restored : OwnedHeap}
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored)
    {afterReverse : OwnedHeap}
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse) :
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute afterReverse.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have callerField := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  obtain ⟨cleanAttrs,cleanOrder,cleanTyped⟩ := ufReadAttribute_beforeType callerField
  have cleanHeap := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ cleanTyped (by trivial)
  have cleanField : readAttribute cleaned.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,cleanHeap] using callerField
  have prefixField := (sourceUfPrefix_namedFieldFrame (address := targets.lp) (name := "djs_forest")
    (by decide) (by decide) (by decide) prefixRun).trans cleanField
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have field : readAttribute afterReverse.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixField
  have inputs := sourceUfHeaderReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs cleanup
  cases outerUnpack with
  | unpack read length =>
    have equal := Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    exact ⟨by simp [equal,ufInsertionTupleValues],by simp [equal,ufInsertionTupleValues],
      by simp [equal,ufInsertionTupleValues],field⟩

end LNF.Reducible.DfsD3
