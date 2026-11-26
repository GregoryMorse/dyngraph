import LNF.Reducible.SourceUfFallbackRetainedOwners
import LNF.Reducible.SourceUfForeignRestoreRows

/-! Native entry memory for the fallback helper child block. Derive the old
    tree registry, captured owner transport and protected interval saved rows
    from the actual full prefix; normalize actual row values internally. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private def PointFrame (before after : OwnedHeap) (address : Nat) : Prop :=
  after.heap address = before.heap address ∧ after.owners address = before.owners address

private theorem point_trans {a b c : OwnedHeap} {address : Nat}
    (first : PointFrame a b address) (last : PointFrame b c address) : PointFrame a c address :=
  ⟨last.1.trans first.1,last.2.trans first.2⟩

private theorem assign_point {before after : OwnedHeap} {tree address : Nat}
    {name : String} {value : Value} (different : address ≠ tree)
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    PointFrame before after address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap tree <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  exact ⟨treeAttributeAssign_other typed (ownedTreeAttributeAssign_heapRun run) different,
    by rw [ownedTreeAttributeAssign_owners run]⟩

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

theorem sourceUfForeignFallbackReject_restorePrefix_entryMemory {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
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
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after) :
    TreeFieldRegistry after targets.tree ∧
    (∀ address role, captured.owners address = some role → after.owners address = some role) := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have dryStorage := sourceUfDryCall_storage caller.2.1.core.live caller.2.1.core.fields dry
  have dryGraph := sourceUfDryCall_graphRegistry caller.2.1.successors dry
  have dryCaller := dryStorage.2.2 _ _ caller.2.2.1
  have treeOwned := dryStorage.2.1.owned
  have separate : targets.tree ≠ self := storage_roles_separate _ _ _ _ _ treeOwned dryCaller (by simp)
  have counterFrame := assign_point separate fallbackWrite
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using dryCaller
  have enteredLive := ownedTreeAttributeAssign_live dryStorage.1 fallbackWrite
  have enteredRegistry := assign_graph dryGraph.1 fallbackWrite
  have failedOwners := sourceUfFallbackFailure_oldOwners enteredLive enteredRegistry enteredCaller fallback
  obtain ⟨entries,fieldOrder,typed⟩ := dryStorage.2.1.attributes
  have enteredTyped := counterFrame.1.trans typed
  have failedFrame := sourceUfFallbackFailure_oldTreeAttributeFrame enteredLive enteredRegistry
    enteredTyped (counterFrame.2.trans treeOwned) enteredCaller fallback
  have cleanupFrame := sourceUfRejectGraphCleanup_frames cleanup
  have cleanFrame := cleanupFrame.2 _ _ (failedFrame.1.trans enteredTyped) (by trivial)
  have prefixFrame : PointFrame cleaned after targets.tree := by
    cases prefixRun with
    | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
      exact point_trans (point_trans (assign_point separate treeWrite)
        (assign_point separate intervalWrite)) (assign_point separate reverseWrite)
  have afterOwners : ∀ address role, captured.owners address = some role → after.owners address = some role := by
    intro address role owned
    have probedOwned := dryStorage.2.2 _ _ (caller.2.2.2 address role owned)
    have enteredOwned : entered.owners address = some role := by
      simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using probedOwned
    have failedOwned := failedOwners address role enteredOwned
    have cleanOwned : cleaned.owners address = some role := by
      simpa only [cleanupFrame.1] using failedOwned
    cases prefixRun with
    | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
      simpa only [ownedTreeAttributeAssign_owners reverseWrite,ownedTreeAttributeAssign_owners intervalWrite,
        ownedTreeAttributeAssign_owners treeWrite] using cleanOwned
  have afterDryOwners : ∀ address role, dryAfter.owners address = some role → after.owners address = some role := by
    intro address role owned
    have enteredOwned : entered.owners address = some role := by
      simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using owned
    have failedOwned := failedOwners address role enteredOwned
    have cleanOwned : cleaned.owners address = some role := by
      simpa only [cleanupFrame.1] using failedOwned
    cases prefixRun with
    | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
      simpa only [ownedTreeAttributeAssign_owners reverseWrite,ownedTreeAttributeAssign_owners intervalWrite,
        ownedTreeAttributeAssign_owners treeWrite] using cleanOwned
  have objectFrame := prefixFrame.1.trans (cleanFrame.trans (failedFrame.1.trans counterFrame.1))
  refine ⟨⟨afterDryOwners _ _ treeOwned,⟨entries,fieldOrder,objectFrame.trans typed⟩,?_⟩,afterOwners⟩
  intro name role declared receiver read
  have oldRead : readAttribute dryAfter.heap (.reference targets.tree) name = some receiver := by
    simpa only [readAttribute,objectFrame] using read
  obtain ⟨address,equal,owned⟩ := dryStorage.2.1.fields name role declared receiver oldRead
  exact ⟨address,equal,afterDryOwners address role owned⟩

theorem sourceUfForeignFallbackReject_restoreChild_entryMemory {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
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
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {rows : List UfSavedRow} {childState : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after childState) :
    TreeFieldRegistry childState targets.tree ∧ UfInsertionSavedMemory childState saved ∧
    (∀ address role, captured.owners address = some role → childState.owners address = some role) ∧
    PrivateStorageFrame after childState ∧
    childState.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    (∀ intervalRows : List UfSavedRow, (∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values) →
      ∀ row, row ∈ intervalRows → childState.heap row.source = captured.heap row.source) := by
  have current := sourceUfForeignFallbackReject_restorePrefix_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have inputs := sourceUfForeignFallbackReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have frames := sourceUfForeignFallbackReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have oldOwners := sourceUfCapture_childRowOwners storage reads capture normalized.2
  have currentOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.children rows →
      after.owners row.row = some (.childList row.key) :=
    fun row member => current.2 _ _ (oldOwners row member)
  have history := sourceUfInsertionCapture_history storage capture
  have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := sourceUfOldRowsRestore_entryFrame current.1 currentOwners (by intro key token; simp)
    (current.2 _ _ targetOwner) (by intro token; simp) normalized.1
  have memory : UfInsertionSavedMemory childState saved := ⟨snapshotSavedMemory_privateFrame inputs.1.dfs frame.1,
    (frame.1 _ _ inputs.1.childRowsOwned).2.trans inputs.1.childRowsOwned,
    (frame.1 _ _ inputs.1.intervalRowsOwned).2.trans inputs.1.intervalRowsOwned⟩
  refine ⟨frame.2.1,memory,?_,frame.1,(frame.1 _ _ inputs.1.intervalRowsOwned).1.trans frames.2.1,?_⟩
  · intro address role owned
    simpa only [frame.2.2] using current.2 address role owned
  · intro intervalRows intervalSelection row member
    have capturedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := capturedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact (frame.1 _ _ (current.2 _ _ owned)).1.trans
      (frames.2.2.2.2.2 intervalRows intervalSelection row member)

end LNF.Reducible.DfsD3
