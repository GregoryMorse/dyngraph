import LNF.Reducible.SourceUfHeaderChildReceiver

/-! Early rejection saved-row frames and original child dictionary/array
restoration, derived from capture and actual registration/DFS/cleanup/prefix.
No desired after-state certificate is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem caller_context {before captured registered inserted probed : OwnedHeap}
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
    SnapshotPayloadFrame captured probed ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
    probed.owners self = some (.privateStorage token) := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧ SnapshotPayloadFrame captured registered ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.2.1,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have actual := sourceCallerInsertionDfsRun_result insertedStorage dfs
  refine ⟨snapshotPayloadFrame_trans reg.2.2.1
    (snapshotPayloadFrame_trans (sourceCallerEdgeRun_snapshotFrame registeredStorage edge) actual.2.1),actual.1,?_⟩
  have atRegistered := reg.2.2.2 _ _ (owners _ _ selfOwned)
  have atInserted : inserted.owners self = some (.privateStorage token) := by
    simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
  exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs _ _ atInserted

theorem sourceUfHeaderReject_restorePrefix_savedRowFrames {before captured registered inserted probed cleaned after : OwnedHeap}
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
    after.heap saved.childRows = captured.heap saved.childRows ∧
    after.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    after.heap saved.dfs.children = captured.heap saved.dfs.children ∧
    after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals ∧
    (∀ rows : List UfSavedRow, (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.children row.key = some row.values) →
      ∀ row, row ∈ rows → after.heap row.source = captured.heap row.source) ∧
    (∀ rows : List UfSavedRow, (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.intervals row.key = some row.values) →
      ∀ row, row ∈ rows → after.heap row.source = captured.heap row.source) := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  have memory := sourceUfInsertionCapture_savedMemory storage capture
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have dictionary : ∀ address entries order key,
      captured.heap address = some (.dictionary entries order) →
      captured.owners address = some (.privateStorage key) → SnapshotPayloadRegion (.privateStorage key) →
      after.heap address = captured.heap address := by
    intro address entries order key typed owned region
    have first := caller.1 _ _ owned region
    have atProbe := first.1.trans typed
    have clean := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ atProbe trivial
    have prefixFrame := sourceUfRestorePrefix_dictionaryFrame (clean.trans atProbe) prefixRun
    exact prefixFrame.trans (clean.trans first.1)
  have array : ∀ address values key,
      captured.heap address = some (.array values) →
      captured.owners address = some (.privateStorage key) → SnapshotPayloadRegion (.privateStorage key) →
      key ≠ 2 → key ≠ 11 → after.heap address = captured.heap address := by
    intro address values key typed owned region notStack notCursor
    have first := caller.1 _ _ owned region
    have atProbe := first.1.trans typed
    have clean := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ atProbe trivial
    have prefixFrame := sourceUfRestorePrefix_arrayFrame (clean.trans atProbe) prefixRun
    exact prefixFrame.trans (clean.trans first.1)
  refine ⟨dictionary _ _ _ 30 contents.children memory.childRowsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),
    dictionary _ _ _ 30 contents.intervals memory.intervalRowsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),
    dictionary _ _ _ 7 contents.dfs.children.typed memory.dfs.childrenOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),
    dictionary _ _ _ 7 contents.dfs.intervals.typed memory.dfs.intervalsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),?_,?_⟩
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.childCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 33 typed owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]) (by decide) (by decide)
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.intervalCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 34 typed owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]) (by decide) (by decide)

theorem sourceUfHeaderReject_restorePrefix_rowsDomain {before captured registered inserted probed cleaned after : OwnedHeap}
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
    (∀ rows : List UfSavedRow, (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.children row.key = some row.values) →
      UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows) ∧
    (∀ rows : List UfSavedRow, (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.intervals row.key = some row.values) →
      UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows) := by
  have frames := sourceUfHeaderReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs cleanup prefixRun
  have original := sourceUfCapture_savedRowsDomain reads capture
  constructor
  · intro rows selection
    have capturedRows := original.1 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.1 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩
  · intro rows selection
    have capturedRows := original.2 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.2 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩

theorem sourceUfHeaderReject_restoreChild_originalRows {before captured registered inserted probed cleaned after : OwnedHeap}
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
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after restored) :
    restored.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → restored.heap address = before.heap address) := by
  have frames := sourceUfHeaderReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs cleanup prefixRun
  have domains := sourceUfHeaderReject_restorePrefix_rowsDomain storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs cleanup prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have domain := domains.1 (ufNormalizeSavedRows data.dfs.children rows) normalized.2
  have childOrder : data.childOrder = data.dfs.childOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
  have complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.childKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.childrenData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.children] using empty
  obtain ⟨entries,order,typed⟩ := sourceUfOldRowsRestore_entryDictionary restore
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.1.trans contents.children) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).1 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  exact ⟨restoredRows.1.trans reads.children.symm,restoredRows.2.2⟩

end LNF.Reducible.DfsD3
