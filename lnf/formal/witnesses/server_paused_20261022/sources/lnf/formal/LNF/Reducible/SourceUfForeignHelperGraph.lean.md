import LNF.Reducible.SourceUfForeignHelperReferences
import LNF.Reducible.SourceUfForeignPairedGraphRollback
import LNF.Reducible.SourceUfRestoreGraphFrames

/-! Actual full fallback restore helper frames native graph dictionaries and
sets. Every receiver and ownership exclusion is derived from original storage
and actual caller/fallback history; no desired AFTER frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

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

theorem sourceUfForeignFallbackReject_restoreHelper_graphFrame {before captured registered inserted probed dryAfter entered failed cleaned : OwnedHeap} {layout : TreeConstructorLayout}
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
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    (∀ address entries order, cleaned.heap address = some (.dictionary entries order) →
      cleaned.owners address = some (.privateStorage 5) → final.heap address = cleaned.heap address) ∧
    (∀ address values, cleaned.heap address = some (.set values) → final.heap address = cleaned.heap address) ∧
    final.owners = cleaned.owners := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have dryStorage := sourceUfDryCall_storage caller.2.1.core.live caller.2.1.core.fields dry
  have dryGraph := sourceUfDryCall_graphRegistry caller.2.1.successors dry
  have dryCaller := dryStorage.2.2 _ _ caller.2.2.1
  have history := sourceUfInsertionCapture_history storage capture
  have oldOwners := maintainedHistory_oldOwners storage history
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using dryCaller
  have enteredLive := ownedTreeAttributeAssign_live dryStorage.1 fallbackWrite
  have enteredGraph := assign_graph dryGraph.1 fallbackWrite
  have enteredOwners : ∀ address role, dryAfter.owners address = some role → entered.owners address = some role := by
    intro address role owned
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using owned
  have failureOwners := sourceUfFallbackFailure_oldOwners enteredLive enteredGraph enteredCaller fallback
  have cleanupFrames := sourceUfRejectGraphCleanup_frames cleanup
  have probedOwners : ∀ address role, probed.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    rw [cleanupFrames.1]
    exact failureOwners _ _ (enteredOwners _ _ (dryStorage.2.2 _ _ owned))
  have currentOwners : ∀ address role, before.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    exact probedOwners _ _ (caller.2.2.2 _ _ (oldOwners _ _ owned))
  obtain ⟨treeAttrs,treeOrder,probedTreeTyped⟩ := dryStorage.2.1.attributes
  have treeDifferent : targets.tree ≠ self := by
    intro same
    have treeOwned := caller.2.1.core.fields.owned
    rw [same,caller.2.2.1] at treeOwned
    cases treeOwned
  have counterTree := ufAttributeAssign_other treeDifferent fallbackWrite
  have enteredTree : entered.heap targets.tree = some (.attributes treeAttrs treeOrder) := counterTree.trans probedTreeTyped
  have fallbackTree := sourceUfFallbackFailure_oldTreeAttributeFrame enteredLive enteredGraph enteredTree
    (enteredOwners _ _ dryStorage.2.1.owned) enteredCaller fallback
  have cleanupTree := cleanupFrames.2 _ _ (fallbackTree.1.trans enteredTree) (by trivial)
  have cleanTree := cleanupTree.trans (fallbackTree.1.trans counterTree)
  have cleanRegistry : TreeFieldRegistry cleaned targets.tree := by
    refine ⟨by rw [cleanupFrames.1]; exact failureOwners _ _ (enteredOwners _ _ dryStorage.2.1.owned),⟨treeAttrs,treeOrder,cleanTree.trans probedTreeTyped⟩,?_⟩
    intro name role declared receiver read
    have oldRead : readAttribute dryAfter.heap (.reference targets.tree) name = some receiver := by
      simpa only [readAttribute,cleanTree] using read
    obtain ⟨address,reference,owned⟩ := dryStorage.2.1.fields name role declared receiver oldRead
    exact ⟨address,reference,by rw [cleanupFrames.1]; exact failureOwners _ _ (enteredOwners _ _ owned)⟩
  have treeFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have originalChild : readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    cases capture with
    | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
      cases dfs with
      | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,treeFrame] using originalChild
  have dryChild := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") probedChild dry
  have childRead : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanTree] using dryChild
  have callerForest := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have dryForest := sourceUfDryCall_namedField (by decide : "djs_forest" ≠ "parent") callerForest dry
  have counterLp := ufAttributeAssign_other different fallbackWrite
  have enteredForest : readAttribute entered.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,counterLp] using dryForest
  obtain ⟨lpEntries,lpOrder,enteredLpTyped⟩ := ufReadAttribute_beforeType enteredForest
  have fallbackLp := sourceUfFallbackFailure_existingAttributeFrame enteredLive enteredGraph enteredLpTyped
    (enteredOwners _ _ (dryStorage.2.2 _ _ (caller.2.2.2 _ _ (oldOwners _ _ lpOwned)))) different enteredCaller fallback
  have cleanupLp := cleanupFrames.2 _ _ (fallbackLp.1.trans enteredLpTyped) (by trivial)
  have forestRead : readAttribute cleaned.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,cleanupLp,fallbackLp.1] using enteredForest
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
  have inputs := sourceUfForeignFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup
  exact ⟨fun address entries order typed owned => sourceUfInsertionRestore_graphDictionaryFrame typed owned
      inputs.2.2.2.2.1 cleanRegistry childRead forestRead (currentOwners _ _ forestOwned) targetOwners run,
    fun address values typed => sourceUfInsertionRestore_setFrame typed run,
    sourceUfInsertionRestore_owners run⟩

end LNF.Reducible.DfsD3
