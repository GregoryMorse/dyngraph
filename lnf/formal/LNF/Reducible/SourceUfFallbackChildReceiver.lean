module

import LNF.Reducible.SourceRebuildOldTreeAttributes
public import LNF.Reducible.SourceUfFallbackRestoreRows
import LNF.Reducible.SourceUfTreeReceiver

public section

/-! Actual fallback receiver binding. The original tree field is derived from
    capture, preserved through registration/DFS/counter/failed rebuild/cleanup,
    then read after actual helper-prefix and child-row slice execution. -/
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

private theorem snapshotTupleValues_injective {left right : DfsRestoreInputs}
    (equal : snapshotTupleValues left = snapshotTupleValues right) : left = right := by
  cases left
  cases right
  simp_all [snapshotTupleValues]

private theorem capture_childReceiver {before captured : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
  cases capture with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    cases dfs with
    | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField

theorem sourceUfFallbackFailure_oldTreeAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest address token : Nat}
    {mode : Option Nat} {entries : String → Option Value} {order : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries order))
    (owned : before.owners address = some .treeAttributes)
    (callerOwned : before.owners self = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest mode before after) :
    after.heap address = before.heap address ∧ after.owners address = some .treeAttributes := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_oldTreeAttributeFrame live registry typed owned callerOwned dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    exact ⟨(memory.objects _ _ (first.1.trans typed)).trans first.1,
      memory.owners _ _ (first.2.trans owned)⟩

theorem sourceUfFallbackReject_restoreChild_receiver {before captured registered inserted probed entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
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
    {count cost : Int}
    (_fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {sliced : OwnedHeap} {rows : List UfSavedRow} {childTarget : Nat}
    (slices : SourceUfSavedRowsRestoreRun saved.childRows saved.dfs.children rows after sliced)
    (field : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference childTarget)) :
    childTarget = targets.children := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    lpOwned forestOwned reads items capture registration edge dfs
  have original := capture_childReceiver capture
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,callerFrame] using original
  have treeOwned := caller.2.1.core.fields.owned
  have separate : targets.tree ≠ self := storage_roles_separate _ _ _ _ _ treeOwned caller.2.2 (by simp)
  have actual := ownedTreeAttributeAssign_heapRun fallbackWrite
  have counterFrame : entered.heap targets.tree = probed.heap targets.tree := by
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType _fallbackRead
    exact treeAttributeAssign_other typed actual separate
  have enteredChild : readAttribute entered.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,counterFrame] using probedChild
  obtain ⟨entries,fieldOrder,enteredTyped⟩ := ufReadAttribute_beforeType enteredChild
  have enteredOwner : entered.owners targets.tree = some .treeAttributes := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using treeOwned
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using caller.2.2
  have fallbackFrame := sourceUfFallbackFailure_oldTreeAttributeFrame
    (ownedTreeAttributeAssign_live caller.2.1.core.live fallbackWrite)
    (assign_graph caller.2.1.successors fallbackWrite) enteredTyped enteredOwner enteredCaller fallback
  have cleanFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _
    (fallbackFrame.1.trans enteredTyped) (by trivial)
  have cleanChild : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanFrame,fallbackFrame.1] using enteredChild
  have prefixChild := (sourceUfPrefix_namedFieldFrame (address := targets.tree)
    (by decide : "succ" ≠ "dfs_tree") (by decide : "succ" ≠ "dfs_int")
    (by decide : "succ" ≠ "dfs_revint") prefixRun).trans cleanChild
  obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType prefixChild
  have sliceFrame : sliced.heap targets.tree = after.heap targets.tree := by
    cases slices with
    | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame typed loop
  have slicedChild : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,sliceFrame] using prefixChild
  exact Value.reference.inj (Option.some.inj (field.symm.trans slicedChild))

theorem sourceUfFallbackReject_restoreHelper_childBlock {before captured registered inserted probed entered failed cleaned : OwnedHeap} {layout : TreeConstructorLayout}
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
    {count cost : Int}
    (_fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    ∃ prefixState childState,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      childState.heap targets.children = before.heap targets.children ∧
      (∀ key address, data.childRefs key = some (.reference address) →
        childState.heap address = before.heap address) := by
  have inputs := sourceUfCaller_registrationDfsFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup
  cases run with
  | @restore outer tree ints rev snap childOld intervalOld childTarget snapshot prefixState sliced childState interState rowState reverseState forestAfter final outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have outerValues : outer = ufInsertionTupleValues targets saved := by
      cases outerUnpack with
      | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    simp only [outerValues,ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq,Value.reference.injEq] at treeLocal intsLocal revLocal snapLocal childLocal intervalLocal
    subst_vars
    have snapshotEqual : snapshot = saved.dfs := by
      cases innerUnpack with
      | unpack read length =>
        exact snapshotTupleValues_injective (Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.1.dfsTuple)))
    subst_vars
    have childEqual := sourceUfFallbackReject_restoreChild_receiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childSlices childField
    subst_vars
    have block := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    have restored := sourceUfFallbackReject_restoreChild_originalRows storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun block
    exact ⟨_,_,prefixRun,block,restored⟩

end LNF.Reducible.DfsD3
