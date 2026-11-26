module

public import LNF.Reducible.SourceUfDryCallLoopState

public section

/-! The actual caller preserves native DFS receiver attributes. Original roles
supply separation from self writes and DFS private frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfAddNode_treeAttributeFrame {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp nodeToken : Nat}
    {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (selfOwned : before.owners self = some (.privateStorage nodeToken))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    after.heap tree = before.heap tree := by
  obtain ⟨attrs,keys,typed⟩ := storage.core.fields.attributes
  have different : tree ≠ self := by
    intro same
    have equal := Option.some.inj (storage.core.fields.owned.symm.trans (same ▸ selfOwned))
    cases equal
  cases run with
  | add succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have a1 := graphCellStore_attributeFrame typed succ
    have a2 := graphCellStore_attributeFrame (a1.trans typed) pred
    have history := sourceAddNodeDfs_history s2 dfs
    have a3 := maintainedHistory_anyAttributeFrame (a2.trans (a1.trans typed)) history
    have initial := a3.trans (a2.trans a1)
    cases loops with
    | assign parentRead parentWrite typeRead typeWrite =>
      have a4 := dictionaryMutation_attributeObjectFrame (initial.trans typed) (dictionaryWrite_dictionaryMutation parentWrite)
      have a5 := dictionaryMutation_attributeObjectFrame (a4.trans (initial.trans typed)) (dictionaryWrite_dictionaryMutation typeWrite)
      have atLoop := a5.trans (a4.trans initial)
      have a6 := sourceUfMakeSetRun_attributeFrame (atLoop.trans typed) makeSet
      cases work with
      | increment read write => exact (ufAttributeAssign_other different write).trans (a6.trans atLoop)

theorem sourceUfRegisterNodesRun_treeAttributeFrame {before after : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets} {nodes : List Int}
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
    (forestRead : sourceOfflineDsuForest before.heap targets.lp = some targets.forest)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (run : SourceUfRegisterNodesRun self successors predecessors targets nodes before after) : after.heap targets.tree = before.heap targets.tree := by
  induction run with
  | done => rfl
  | @next node nodes before middle after head tail ih =>
    have domain := sourceUfAddNode_registrationMemory storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed notGraph notSet lpTyped different forestRead forestOwned head
    have currentForest : sourceOfflineDsuForest middle.heap targets.lp = some targets.forest := by
      simpa only [sourceOfflineDsuForest,readAttribute,domain.2.2.1] using forestRead
    have rest := ih domain.1 domain.2.1
      (domain.2.2.2 _ _ parentOwned) (domain.2.2.2 _ _ typeOwned) (domain.2.2.2 _ _ selfOwned)
      (domain.2.2.1.trans lpTyped) currentForest (domain.2.2.2 _ _ forestOwned)
    exact rest.trans (sourceUfAddNode_treeAttributeFrame storage predRegistry selfOwned head)

theorem sourceUfCaller_registrationDfs_treeAttributeFrame {before captured registered inserted probed : OwnedHeap}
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
 : probed.heap targets.tree = before.heap targets.tree := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧ registered.heap targets.tree = captured.heap targets.tree ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      have treeFrame := sourceUfRegisterNodesRun_treeAttributeFrame current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,treeFrame,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  obtain ⟨entries,keys,typed⟩ := storage.core.fields.attributes
  have treeAtRegistered := reg.2.2.1.trans (frame _ _ typed)
  have treeAtInserted := (sourceCallerEdgeRun_nonSetFrame edge _ _ (treeAtRegistered.trans typed) trivial).trans treeAtRegistered
  have treeOwnerInserted : inserted.owners targets.tree = some .treeAttributes := by
    simpa only [sourceCallerEdgeRun_owners edge] using reg.2.2.2 _ _ (owners _ _ storage.core.fields.owned)
  exact (sourceCallerInsertionDfsRun_observerAttributeFrame insertedStorage
    (treeAtInserted.trans typed) treeOwnerInserted (by decide) dfs).trans treeAtInserted

end LNF.Reducible.DfsD3
