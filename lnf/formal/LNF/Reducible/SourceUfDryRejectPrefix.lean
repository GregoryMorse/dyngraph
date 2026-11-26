module

public import LNF.Reducible.SourceUfRejectCallerInputs

public section

/-! Necessary helper entry facts AFTER actual rejection cleanup. The complete
    literal prefix restores its three self references and protects saved inputs.
    Current live storage/tree fields and captured owners are derived through
    actual native cleanup, without an AFTER storage certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem discard_storage {before after : OwnedHeap} {tree dictionary : Nat} {key value : Int} {had : Bool}
    (live : StorageLive before) (fields : TreeFieldRegistry before tree)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    StorageLive after ∧ TreeFieldRegistry after tree := by
  cases run with
  | skip => exact ⟨live,fields⟩
  | discard read call =>
    have afterLive := sourceLnfEffectHistory_live live (sourceLnfNativeSet_effectHistory call)
    refine ⟨afterLive,?_⟩
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · simpa only [same] using fields
    · exact (treeFieldRegistry_set fields mutation).1

private theorem cleanup_storage {before after : OwnedHeap} {tree succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    (live : StorageLive before) (fields : TreeFieldRegistry before tree)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    StorageLive after ∧ TreeFieldRegistry after tree ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  have owners := (sourceUfRejectGraphCleanup_frames run).1
  cases run with
  | cleanup successor predecessor =>
    have first := discard_storage live fields successor
    have second := discard_storage first.1 first.2 predecessor
    exact ⟨second.1,second.2,fun address role owned => by rw [owners]; exact owned⟩

private theorem caller_storage {before captured registered inserted probed : OwnedHeap}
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
 :
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      (∀ address role, captured.owners address = some role → probed.owners address = some role) := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have actual := sourceCallerInsertionDfsRun_result insertedStorage dfs
  refine ⟨actual.1, ?_⟩
  intro address role owned
  have atRegistered := reg.2.2 address role owned
  have atInserted : inserted.owners address = some role := by
    simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
  exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs address role atInserted


theorem sourceUfDryReject_restorePrefix_savedInputs {before captured registered inserted probed dryAfter cleaned after : OwnedHeap}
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
  have initialData := sourceUfCaller_dryRejectCleanup_savedInputs storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different forestOwned reads items capture registration edge dfs dry cleanup
  have preserved := sourceUfRestorePrefix_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2 prefixRun
  exact ⟨preserved.1,preserved.2.1,preserved.2.2.1,preserved.2.2.2.1,preserved.2.2.2.2.1,
    preserved.2.2.2.2.2.1,preserved.2.2.2.2.2.2,
    sourceUfRestorePrefix_savedReferences initialData.2.2.2.2.1 prefixRun⟩

theorem sourceUfDryReject_restorePrefix_storage {before captured registered inserted probed dryAfter cleaned after : OwnedHeap}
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
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after) :
    StorageLive after ∧ TreeFieldRegistry after targets.tree ∧
      (∀ address role, captured.owners address = some role → after.owners address = some role) := by
  have caller := caller_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have probe := sourceUfDryCall_storage caller.1.core.live caller.1.core.fields dry
  have current := cleanup_storage probe.1 probe.2.1 cleanup
  have scalar := sourceUfPrefix_scalarWrites prefixRun
  refine ⟨sourceUfScalarWrites_live current.1 scalar,
    sourceUfScalarWrites_treeRegistry current.2.1 scalar, ?_⟩
  intro address role owned
  have atProbe := caller.2 address role owned
  have atDry := probe.2.2 address role atProbe
  simpa only [sourceUfScalarWrites_owners scalar] using current.2.2 address role atDry

end LNF.Reducible.DfsD3
