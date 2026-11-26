import LNF.Reducible.SourceUfRejectCallerInputs

/-! Native saved inputs for the established-header early rejection. Actual
capture/registration/edge/DFS and graph cleanup execute; there is no dry call. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfHeaderReject_savedInputs {before captured registered inserted probed after : OwnedHeap}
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
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred probed after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have inputs := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  exact sourceUfRejectGraphCleanup_nativeSavedInputs inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
    inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2.1 cleanup

end LNF.Reducible.DfsD3
