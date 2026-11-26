module

public import LNF.Reducible.SourceUfDryCallRestorePrefix

public section

/-! Raw saved row identities and value sources through the actual caller probe
    and restore prefix; complete original child/interval restore subphases. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dryCall_dictionaryFrame {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfDryCallRun layout x y before after result body) : after.heap address = before.heap address := by
  cases run with
  | call dispatch argument callee =>
    have first := (allocateOwned_existingObjects argument) _ _ typed
    exact (sourceUfDryRunExtend_dictionaryFrame (first.trans typed) callee).1.trans first

private theorem dryCall_arrayFrame {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome} {address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceUfDryCallRun layout x y before after result body) : after.heap address = before.heap address := by
  cases run with
  | call dispatch argument callee =>
    have first := (allocateOwned_existingObjects argument) _ _ typed
    exact (sourceUfDryRunExtend_arrayFrame (first.trans typed) callee).1.trans first

private theorem caller_snapshotFrame {before captured registered inserted probed : OwnedHeap}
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
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧ SnapshotPayloadFrame captured registered := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have actual := sourceCallerInsertionDfsRun_result insertedStorage dfs
  exact ⟨snapshotPayloadFrame_trans reg.2.2
    (snapshotPayloadFrame_trans (sourceCallerEdgeRun_snapshotFrame registeredStorage edge) actual.2.1),actual.1⟩

theorem sourceUfDryCall_restorePrefix_savedRowFrames {before captured registered inserted probed dryAfter after : OwnedHeap}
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
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after) :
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
      ∀ row, row ∈ rows → after.heap row.source = captured.heap row.source) ∧
    (∃ entries order, after.heap targets.children = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap targets.intervals = some (.dictionary entries order)) := by
  have caller := caller_snapshotFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have memory := sourceUfInsertionCapture_savedMemory storage capture
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have dictionary : ∀ address entries order,
      captured.heap address = some (.dictionary entries order) →
      captured.owners address = some (.privateStorage 30) → after.heap address = captured.heap address := by
    intro address entries order typed owned
    have first := (caller.1 _ _ owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole])).1
    have second := dryCall_dictionaryFrame (first.trans typed) dry
    exact (sourceUfRestorePrefix_dictionaryFrame (second.trans (first.trans typed)) prefixRun).trans (second.trans first)
  have array : ∀ address values key,
      captured.heap address = some (.array values) →
      captured.owners address = some (.privateStorage key) → SnapshotPayloadRegion (.privateStorage key) →
      after.heap address = captured.heap address := by
    intro address values key typed owned region
    have first := (caller.1 _ _ owned region).1
    have second := dryCall_arrayFrame (first.trans typed) dry
    exact (sourceUfRestorePrefix_arrayFrame (second.trans (first.trans typed)) prefixRun).trans (second.trans first)
  have childDictionary : after.heap saved.dfs.children = captured.heap saved.dfs.children := by
    have first := (caller.1 _ _ memory.dfs.childrenOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole])).1
    have second := dryCall_dictionaryFrame (first.trans contents.dfs.children.typed) dry
    exact (sourceUfRestorePrefix_dictionaryFrame (second.trans (first.trans contents.dfs.children.typed)) prefixRun).trans (second.trans first)
  have intDictionary : after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals := by
    have first := (caller.1 _ _ memory.dfs.intervalsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole])).1
    have second := dryCall_dictionaryFrame (first.trans contents.dfs.intervals.typed) dry
    exact (sourceUfRestorePrefix_dictionaryFrame (second.trans (first.trans contents.dfs.intervals.typed)) prefixRun).trans (second.trans first)
  refine ⟨dictionary _ _ _ contents.children memory.childRowsOwned,
    dictionary _ _ _ contents.intervals memory.intervalRowsOwned,childDictionary,intDictionary,?_,?_,?_,?_⟩
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.childCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 33 typed owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole])
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.intervalCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 34 typed owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole])
  · obtain ⟨address,entries,order,reference,typed,owned⟩ := caller.2.core.children.dictionary
    have equal := Value.reference.inj reference
    subst address
    have second := dryCall_dictionaryFrame typed dry
    exact ⟨entries,order,(sourceUfRestorePrefix_dictionaryFrame (second.trans typed) prefixRun).trans (second.trans typed)⟩
  · obtain ⟨clock⟩ := caller.2.core.clock
    have equal := Value.reference.inj clock.intervalReference
    have typed : probed.heap targets.intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
      simpa only [equal] using clock.intervalHeap
    have second := dryCall_dictionaryFrame typed dry
    exact ⟨clock.intervalEntries,clock.intervalOrder,
      (sourceUfRestorePrefix_dictionaryFrame (second.trans typed) prefixRun).trans (second.trans typed)⟩

theorem sourceUfDryCall_restorePrefix_rowsDomain {before captured registered inserted probed dryAfter after : OwnedHeap}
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
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after) :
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
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have original := sourceUfCapture_savedRowsDomain reads capture
  constructor
  · intro rows selection
    have capturedRows := original.1 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.1 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩
  · intro rows selection
    have capturedRows := original.2 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.2.1 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩

theorem sourceUfDryCall_restorePrefix_childrenRestore {before captured registered inserted probed dryAfter after : OwnedHeap}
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
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (selection : (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.children row.key = some row.values))
    (complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after restored) :
    restored.heap targets.children = before.heap targets.children ∧
    (∀ row, row ∈ rows → restored.heap row.row = before.heap row.row) ∧
    (∀ key address, data.childRefs key = some (.reference address) → restored.heap address = before.heap address) := by
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have domains := sourceUfDryCall_restorePrefix_rowsDomain storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have currentRefs := (frames.1).trans contents.children
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.1
  have domain := domains.1 rows selection
  have result := sourceUfInsertionRestore_oldRows currentRefs typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).1 complete
    domain.1 domain.2.2 domain.2.1 restore
  exact ⟨result.1.trans reads.children.symm,result.2⟩

theorem sourceUfDryCall_restorePrefix_intervalsRestore {before captured registered inserted probed dryAfter after : OwnedHeap}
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
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (selection : (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.intervals row.key = some row.values))
    (complete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows after restored) :
    restored.heap targets.intervals = before.heap targets.intervals ∧
    (∀ row, row ∈ rows → restored.heap row.row = before.heap row.row) ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → restored.heap address = before.heap address) := by
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have domains := sourceUfDryCall_restorePrefix_rowsDomain storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have currentRefs := (frames.2.1).trans contents.intervals
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.2
  have domain := domains.2 rows selection
  have result := sourceUfInsertionRestore_oldRows currentRefs typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).2 complete
    domain.1 domain.2.2 domain.2.1 restore
  exact ⟨result.1.trans reads.intervals.symm,result.2⟩

end LNF.Reducible.DfsD3
