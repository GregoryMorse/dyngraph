import LNF.Reducible.SourceUfHeaderHelperReferences
import LNF.Reducible.SourceUfHeaderPairedGraphRollback
import LNF.Reducible.SourceUfRestoreGraphFrames

/-! Actual full fallback restore helper frames native graph dictionaries and
sets. Every receiver and ownership exclusion is derived from original storage
and actual caller history; no desired AFTER frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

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
    probed.owners self = some (.privateStorage token) ∧
    (∀ address role, captured.owners address = some role → probed.owners address = some role) := by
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
    (snapshotPayloadFrame_trans (sourceCallerEdgeRun_snapshotFrame registeredStorage edge) actual.2.1),actual.1,?_,?_⟩
  · have atRegistered := reg.2.2.2 _ _ (owners _ _ selfOwned)
    have atInserted : inserted.owners self = some (.privateStorage token) := by
      simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
    exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs _ _ atInserted
  · intro address role owned
    have atRegistered := reg.2.2.2 address role owned
    have atInserted : inserted.owners address = some role := by
      simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
    exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs address role atInserted

theorem sourceUfHeaderReject_restoreHelper_graphFrame {before captured registered inserted probed cleaned : OwnedHeap}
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
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    (∀ address entries order, cleaned.heap address = some (.dictionary entries order) →
      cleaned.owners address = some (.privateStorage 5) → final.heap address = cleaned.heap address) ∧
    (∀ address values, cleaned.heap address = some (.set values) → final.heap address = cleaned.heap address) ∧
    final.owners = cleaned.owners := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have history := sourceUfInsertionCapture_history storage capture
  have oldOwners := maintainedHistory_oldOwners storage history
  have cleanupFrames := sourceUfRejectGraphCleanup_frames cleanup
  have currentOwners : ∀ address role, before.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    rw [cleanupFrames.1]
    exact caller.2.2.2 _ _ (oldOwners _ _ owned)
  obtain ⟨treeAttrs,treeOrder,probedTreeTyped⟩ := caller.2.1.core.fields.attributes
  have cleanTree := cleanupFrames.2 _ _ probedTreeTyped (by trivial)
  have cleanRegistry : TreeFieldRegistry cleaned targets.tree := by
    refine ⟨by rw [cleanupFrames.1]; exact caller.2.1.core.fields.owned,
      ⟨treeAttrs,treeOrder,cleanTree.trans probedTreeTyped⟩,?_⟩
    intro name role declared receiver read
    have oldRead : readAttribute probed.heap (.reference targets.tree) name = some receiver := by
      simpa only [readAttribute,cleanTree] using read
    obtain ⟨address,reference,owned⟩ := caller.2.1.core.fields.fields name role declared receiver oldRead
    exact ⟨address,reference,by rw [cleanupFrames.1]; exact owned⟩
  have treeFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have originalChild : readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    cases capture with
    | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
      cases dfs with
      | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField
  have childRead : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanTree,treeFrame] using originalChild
  have callerForest := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  obtain ⟨lpEntries,lpOrder,probedLpTyped⟩ := ufReadAttribute_beforeType callerForest
  have cleanupLp := cleanupFrames.2 _ _ probedLpTyped (by trivial)
  have forestRead : readAttribute cleaned.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,cleanupLp] using callerForest
  have targetOwners : ∀ target, target ∈ [targets.children,targets.intervals,targets.reverse,targets.parents,targets.types] → cleaned.owners target ≠ some (.privateStorage 5) := by
    have childOwner := currentOwners _ _ (childRegistry_dictionaryOwned storage.core.children)
    obtain ⟨clock⟩ := storage.core.clock
    have intSame := Value.reference.inj clock.intervalReference
    have revSame := Value.reference.inj clock.reverseReference
    have intOwner := currentOwners _ _ clock.intervalOwned
    have revOwner := currentOwners _ _ clock.reverseOwned
    have parOwner := currentOwners _ _ parentOwned
    have typeOwner := currentOwners _ _ typeOwned
    intro target member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · simp [childOwner]
    · simpa only [intSame,intOwner] using (by decide : (some StorageRole.intervalDictionary : Option StorageRole) ≠ some (.privateStorage 5))
    · simpa only [revSame,revOwner] using (by decide : (some StorageRole.reverseDictionary : Option StorageRole) ≠ some (.privateStorage 5))
    · rw [parOwner]; cases parentAllowed <;> simp_all
    · rw [typeOwner]; cases typeAllowed <;> simp_all
  have inputs := sourceUfHeaderReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs cleanup
  exact ⟨fun address entries order typed owned => sourceUfInsertionRestore_graphDictionaryFrame typed owned
      inputs.2.2.2.2.1 cleanRegistry childRead forestRead (currentOwners _ _ forestOwned) targetOwners run,
    fun address values typed => sourceUfInsertionRestore_setFrame typed run,
    sourceUfInsertionRestore_owners run⟩

end LNF.Reducible.DfsD3
