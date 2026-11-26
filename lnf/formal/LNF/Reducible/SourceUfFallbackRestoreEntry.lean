module

public import LNF.Reducible.SourceUfFallbackRejectInputs
import LNF.Reducible.SourceUfNormalizedRows

public section

/-! Native restore entry after the failed-fallback cleanup. The first actual
three assignments recover the original DFS references. Native row reads, not
proof annotations on rows, determine normalized values and saved array contents.
Full receiver/old-row rollback, interval interleaving and suffix remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem selected_contents {heap : Heap} {address : Nat}
    {payload : Int → Option (List Value)} {order : List Int} {rows : List UfSavedRow}
    (copy : SnapshotDictionaryLists heap address payload order)
    (selection : ∀ row, row ∈ rows →
      readSubscript heap (.reference address) (.integer row.key) = some (.reference row.source) ∧
      payload row.key = some row.values) : UfSavedRowsContents heap rows := by
  intro row member
  have selected := selection row member
  have entry : snapshotStoredEntries heap address row.key = some (.reference row.source) := by
    simpa only [readSubscript,copy.typed] using selected.1
  obtain ⟨cell,values,reference,typed,actual⟩ := copy.cells _ _ entry
  have cellEqual := Value.reference.inj reference
  have valuesEqual := Option.some.inj (actual.symm.trans selected.2)
  simpa only [← cellEqual,valuesEqual] using typed

theorem sourceUfSavedChildRows_nativeDomain {before after : OwnedHeap}
    {target : Nat} {saved : UfInsertionSaved} {data : UfInsertionPayload} {rows : List UfSavedRow}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfOldRowsRestoreRun target saved.childRows saved.dfs.children rows before after) :
    SourceUfOldRowsRestoreRun target saved.childRows saved.dfs.children
      (ufNormalizeSavedRows data.dfs.children rows) before after ∧
    (∀ row, row ∈ ufNormalizeSavedRows data.dfs.children rows →
      readSubscript before.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript before.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values) ∧
    UfSavedRowsContents before.heap (ufNormalizeSavedRows data.dfs.children rows) := by
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children rfl rfl run
  exact ⟨normalized.1,normalized.2,selected_contents contents.dfs.children
    (fun row member => (normalized.2 row member).2)⟩

theorem sourceUfSavedIntervalRows_nativeDomain {before after : OwnedHeap}
    {target : Nat} {saved : UfInsertionSaved} {data : UfInsertionPayload} {rows : List UfSavedRow}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfOldRowsRestoreRun target saved.intervalRows saved.dfs.intervals rows before after) :
    SourceUfOldRowsRestoreRun target saved.intervalRows saved.dfs.intervals
      (ufNormalizeSavedRows data.dfs.intervals rows) before after ∧
    (∀ row, row ∈ ufNormalizeSavedRows data.dfs.intervals rows →
      readSubscript before.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript before.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values) ∧
    UfSavedRowsContents before.heap (ufNormalizeSavedRows data.dfs.intervals rows) := by
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.intervals contents.dfs.intervals rfl rfl run
  exact ⟨normalized.1,normalized.2,selected_contents contents.dfs.intervals
    (fun row member => (normalized.2 row member).2)⟩

theorem sourceUfFallbackReject_restorePrefix_savedInputs {before captured registered inserted probed entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {count cost : Int}
    (_fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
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
  have initialData := sourceUfCaller_registrationDfsFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup
  have preserved := sourceUfRestorePrefix_savedInputs initialData.1 initialData.2.1 initialData.2.2.1
    initialData.2.2.2.1 initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2 prefixRun
  exact ⟨preserved.1,preserved.2.1,preserved.2.2.1,preserved.2.2.2.1,preserved.2.2.2.2.1,
    preserved.2.2.2.2.2.1,preserved.2.2.2.2.2.2,
    sourceUfRestorePrefix_savedReferences initialData.2.2.2.2.1 prefixRun⟩

theorem sourceUfFallbackReject_restoreChild_nativeDomain {before captured registered inserted probed entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {count cost : Int}
    (_fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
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
  have inputs := sourceUfFallbackReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  exact sourceUfSavedChildRows_nativeDomain inputs.2.2.1 restore

end LNF.Reducible.DfsD3
