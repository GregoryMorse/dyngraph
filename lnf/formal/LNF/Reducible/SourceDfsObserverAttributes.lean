module

public import LNF.Reducible.SourceUfDryCallDfsFields
import LNF.Reducible.SourceUfForestReceiver

public section

/-! Existing non-private-frame attribute receivers survive actual DFS history.
The observer owner and separation are BEFORE domains; no AFTER frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem maintainedHistory_observerAttributeFrame {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | allocate head tail ih =>
    have frame := allocateOwned_existingObjects head _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | childStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | intervalStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | array head tail ih =>
    have frame := arrayMutation_attributes _ _ head _ _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | set head tail ih =>
    have frame := setMutation_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphStore head tail ih =>
    have frame := graphCellStore_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | childDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | intervalDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherWrite dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryWrite_dictionaryMutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherDelete dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame

theorem sourceDfsRestore_observerAttributeFrame {before after : OwnedHeap} {tree children intervals reverse childTemporary intervalTemporary address : Nat}
    {snapshot : DfsRestoreInputs} {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore childField child parentField pred rootField roots level clock rev =>
    have first := sourceCopiedRestore_attributeFrame typed child
    have second := sourceShallowRestore_attributeFrame (first.trans typed) pred
    have third := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (second.trans (first.trans typed))
    have fourth := sourceUfOptionalLevel_attributeFrame (third.trans (second.trans (first.trans typed))) level
    have fifth := sourceCopiedRestore_attributeFrame (fourth.trans (third.trans (second.trans (first.trans typed)))) clock
    have sixth := sourceShallowRestore_attributeFrame (fifth.trans (fourth.trans (third.trans (second.trans (first.trans typed))))) rev
    exact sixth.trans (fifth.trans (fourth.trans (third.trans (second.trans first))))

theorem sourceMaintainedHistory_observerAttributeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph address : Nat} {role : StorageRole}
    {entries : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.attributes entries order))
    (owned : before.owners address = some role) (separate : role ≠ privateFrameRole)
    (run : SourceMaintainedHistory tree children intervals reverse graph before after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | primitives head tail ih =>
    have frame := maintainedHistory_observerAttributeFrame typed head
    exact (ih (maintainedHistory_projection storage head) (frame.trans typed)
      (maintainedHistory_oldOwners storage head address role owned)).trans frame
  | privateFrameWrite frameOwned head tail ih =>
    obtain ⟨attrs,keys,frameTyped⟩ := stringKeyWrite_beforeType head
    have frame := stringKeyWrite_roleFrame frameTyped frameOwned head address role owned separate
    exact (ih (maintainedStorage_privateFrameWrite storage frameOwned head) (frame.trans typed) owned).trans frame
  | restore head tail ih =>
    have frame := sourceDfsRestore_observerAttributeFrame typed head
    exact (ih (sourceDfsRestore_maintained storage head) (frame.trans typed)
      (sourceDfsRestore_oldOwners storage head address role owned)).trans frame

theorem sourceCallerInsertionDfsRun_observerAttributeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph pred address : Nat} {role : StorageRole}
    {entries : String → Option Value} {order : List String} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (typed : before.heap address = some (.attributes entries order))
    (owned : before.owners address = some role) (separate : role ≠ privateFrameRole)
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) :
    after.heap address = before.heap address := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have initial := callerGraphStorage_successors shaped
    have joint := maintainedStorage_currentJoint initial rfl graphReads
    have memory := jointBackendStorage_outerMemory joint reads
    exact sourceMaintainedHistory_observerAttributeFrame initial typed owned separate
      (sourceInsertionLiteral_sourceHistory initial memory parents pre post actual)


end LNF.Reducible.DfsD3
