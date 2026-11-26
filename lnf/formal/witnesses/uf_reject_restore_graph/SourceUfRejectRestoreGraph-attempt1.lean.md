import LNF.Reducible.SourceUfRestoreGraphFrames

/-! Derive the complete helper graph frame from ORIGINAL caller storage and
actual capture/registration/DFS/dry/cleanup, without supplied AFTER domains. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem discard_registry {before after : OwnedHeap} {tree dictionary : Nat}
    {key value : Int} {had : Bool} (registry : TreeFieldRegistry before tree)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) : TreeFieldRegistry after tree := by
  cases run with
  | skip => exact registry
  | discard read call =>
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · simpa only [same] using registry
    · exact (treeFieldRegistry_set registry mutation).1

private theorem cleanup_registry {before after : OwnedHeap} {tree succ pred : Nat}
    {x y : Int} {hadSucc hadPred : Bool} (registry : TreeFieldRegistry before tree)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) : TreeFieldRegistry after tree := by
  cases run with
  | cleanup first second => exact discard_registry (discard_registry registry first) second

private theorem caller_storage_graph {before captured registered inserted probed : OwnedHeap}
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


theorem sourceUfReject_restoreHelper_graphFrame {before captured registered inserted probed dryAfter cleaned final : OwnedHeap}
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
    {childRows intervalRows : List UfSavedRow}
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    final.heap successors = cleaned.heap successors ∧
    final.heap predecessors = cleaned.heap predecessors ∧
    (∀ address values, cleaned.heap address = some (.set values) →
      final.heap address = cleaned.heap address) ∧ final.owners = cleaned.owners := by
  have history := sourceUfInsertionCapture_history storage capture
  have oldOwners := maintainedHistory_oldOwners storage history
  have insertedStorage := sourceUfReject_insertedStorage storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned capture registration edge
  have caller := caller_storage_graph storage predRegistry parentOwned typeOwned selfOwned parentAllowed
    typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned
    reads items capture registration edge dfs
  have dryStorage := sourceUfDryCall_storage caller.1.core.live caller.1.core.fields dry
  have cleanupFrames := sourceUfRejectGraphCleanup_frames cleanup
  have currentOwners : ∀ address role, before.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    rw [cleanupFrames.1]
    exact dryStorage.2.2 _ _ (caller.2 _ _ (oldOwners _ _ owned))
  have cleanRegistry := cleanup_registry dryStorage.2.1 cleanup
  have inputs := sourceUfCaller_dryRejectCleanup_savedInputs storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different forestOwned reads items capture registration edge dfs dry cleanup
  have treeFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned
    selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
    different lpOwned forestOwned reads items capture registration edge dfs
  have originalChild : readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    cases capture with
    | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
      cases dfs with
      | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField
  have atProbeChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,treeFrame] using originalChild
  have atDryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") atProbeChild dry
  have cleanField : ∀ address name value,
      readAttribute dryAfter.heap (.reference address) name = some value →
      readAttribute cleaned.heap (.reference address) name = some value := by
    intro address name value field
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType field
    have frame := cleanupFrames.2 _ _ typed (by trivial)
    simpa only [readAttribute,frame] using field
  have childRead := cleanField _ _ _ atDryChild
  have atProbeForest := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned
    typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
    lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have forestRead := cleanField _ _ _ (sourceUfDryCall_namedField
    (by decide : "djs_forest" ≠ "parent") atProbeForest dry)
  have targetOwners : ∀ target, target ∈ [targets.children, targets.intervals, targets.reverse,
      targets.parents, targets.types] → cleaned.owners target ≠ some (.privateStorage 5) := by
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
    · rw [parOwner]
      cases parentAllowed <;> simp_all
    · rw [typeOwner]
      cases typeAllowed <;> simp_all
  have graph := sourceUfReject_graphRows_afterDryCall insertedStorage dfs dry
  have frame : ∀ dictionary, GraphCellRegistry dryAfter dictionary →
      final.heap dictionary = cleaned.heap dictionary := by
    intro dictionary registry
    obtain ⟨entries,order,typed⟩ := registry.typed
    have cleanHeap := cleanupFrames.2 _ _ typed (by trivial)
    have cleanOwned : cleaned.owners dictionary = some (.privateStorage 5) := by
      simpa only [cleanupFrames.1,graphDictionaryRole] using registry.owned
    exact sourceUfInsertionRestore_graphDictionaryFrame (cleanHeap.trans typed) cleanOwned
      inputs.2.2.2.2.1 cleanRegistry childRead forestRead (currentOwners _ _ forestOwned) targetOwners run
  exact ⟨frame _ graph.1,frame _ graph.2.1,
    fun address values typed => sourceUfInsertionRestore_setFrame typed run,
    sourceUfInsertionRestore_owners run⟩

end LNF.Reducible.DfsD3
