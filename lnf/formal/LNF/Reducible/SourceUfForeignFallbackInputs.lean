module

public import LNF.Reducible.SourceUfFallbackRejectInputs
import LNF.Reducible.SourceUfDryCallStorage
import LNF.Reducible.SourceUfRejectPairedRollback

public section

/-! Original capture/registration/insertion/DFS, actual FOREIGN dry-call return,
then fallback counter/cost, failed rebuild and graph cleanup. Derive all saved
helper inputs at cleanup exit; neither arbitrary post-state memory nor the
fallback selection/catch/full helper result is assumed or claimed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_graph {before after : OwnedHeap} {self graph : Nat}
    {name : String} {value : Value}
    (registry : GraphCellRegistry before graph)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    GraphCellRegistry after graph := by
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := ufAttributeAssign_dictionaryFrame typed run
  refine ⟨by simpa only [owners] using registry.owned,⟨entries,order,frame.trans typed⟩,?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,frame] using read
  obtain ⟨cell,values,reference,owned,setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell,values,reference,by simpa only [owners] using owned,(assign_set setRead run).trans setRead⟩


theorem sourceUfDryCall_graphRegistry {before after : OwnedHeap} {graph : Nat} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome}
    (registry : GraphCellRegistry before graph)
    (run : SourceUfDryCallRun layout x y before after result body) :
    GraphCellRegistry after graph ∧ after.heap graph = before.heap graph := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dict := sourceUfDryCall_dictionaryFrame typed run
  refine ⟨⟨dict.2.trans registry.owned,⟨entries,order,dict.1.trans typed⟩,?_⟩,dict.1⟩
  intro key value read
  have old : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,dict.1] using read
  obtain ⟨cell,values,reference,owned,setTyped⟩ := registry.cells key value old
  have row := sourceUfDryCall_setFrame setTyped run
  exact ⟨cell,values,reference,row.2.trans owned,row.1.trans setTyped⟩

theorem sourceUfForeignFallbackReject_savedInputs {before captured registered inserted probed dryAfter entered failed after : OwnedHeap} {layout : TreeConstructorLayout}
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
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    {count cost : Int}
    (_fallbackRead : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have probeInputs := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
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
  have insertedOwner : inserted.owners self = some (.privateStorage token) := by
    simpa only [sourceCallerEdgeRun_owners edge] using reg.2.2 _ _ (owners _ _ selfOwned)
  have probedOwner := sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs _ _ insertedOwner
  have probedStorage := probeInputs.2.2.2.2.2.2.2
  have dryStorage := sourceUfDryCall_storage probedStorage.core.live probedStorage.core.fields dry
  have dryGraph := sourceUfDryCall_graphRegistry probedStorage.successors dry
  have dryOwner := dryStorage.2.2 _ _ probedOwner
  have initial := sourceUfDryCall_savedInputs probedStorage.core.live probeInputs.1 probeInputs.2.1
    probeInputs.2.2.1 probeInputs.2.2.2.1 probeInputs.2.2.2.2.1 probeInputs.2.2.2.2.2.1
    probeInputs.2.2.2.2.2.2.1 dry
  have entry := sourceUfFallbackCounter_savedInputs initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1
    initial.2.2.2.2.1 initial.2.2.2.2.2.1 initial.2.2.2.2.2.2 fallbackWrite
  have enteredRegistry := assign_graph dryGraph.1 fallbackWrite
  have enteredLive := ownedTreeAttributeAssign_live dryStorage.1 fallbackWrite
  have enteredOwner : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using dryOwner
  have failedInputs := sourceUfFallbackFailure_savedInputs enteredLive enteredRegistry enteredOwner entry.1 entry.2.1
    entry.2.2.1 entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2.1 entry.2.2.2.2.2.2 fallback

  exact sourceUfRejectGraphCleanup_nativeSavedInputs failedInputs.1 failedInputs.2.1 failedInputs.2.2.1
    failedInputs.2.2.2.1 failedInputs.2.2.2.2.1 failedInputs.2.2.2.2.2.1 failedInputs.2.2.2.2.2.2 cleanup

end LNF.Reducible.DfsD3
