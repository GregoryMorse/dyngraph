import LNF.Reducible.SourceUfHeaderRejectInputs
import LNF.Reducible.SourceUfFallbackRestoreEntry

/-! Early header reject restore-prefix inputs and normalized child-row domain.
All saved contents and caller references derive from actual native source runs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfHeaderReject_restorePrefix_savedInputs {before captured registered inserted probed cleaned after : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred probed cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  have initialData := sourceUfHeaderReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs cleanup
  have preserved := sourceUfRestorePrefix_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2 prefixRun
  exact ⟨preserved.1,preserved.2.1,preserved.2.2.1,preserved.2.2.2.1,preserved.2.2.2.2.1,
    preserved.2.2.2.2.2.1,preserved.2.2.2.2.2.2,
    sourceUfRestorePrefix_savedReferences initialData.2.2.2.2.1 prefixRun⟩

theorem sourceUfHeaderReject_restoreChild_nativeDomain {before captured registered inserted probed cleaned after : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred probed cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {target : Nat} {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun target saved.childRows saved.dfs.children rows after restored) :
    SourceUfOldRowsRestoreRun target saved.childRows saved.dfs.children
      (ufNormalizeSavedRows data.dfs.children rows) after restored ∧
    (∀ row, row ∈ ufNormalizeSavedRows data.dfs.children rows →
      readSubscript after.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript after.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values) ∧
    UfSavedRowsContents after.heap (ufNormalizeSavedRows data.dfs.children rows) := by
  have inputs := sourceUfHeaderReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs cleanup prefixRun
  exact sourceUfSavedChildRows_nativeDomain inputs.2.2.1 restore

end LNF.Reducible.DfsD3
