module

public import LNF.Reducible.SourceRebuildExistingRows
import LNF.Reducible.SourceNodeClockTreeFrames

public section

/-! Actual preparation preserves existing native child/parent row domains.
No desired after reads or semantic tree certificate is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem domain_frames {before after : Heap} {tree children : Nat} {candidate : Int}
    (domain : SourceRebuildTreeRowDomain before tree children candidate)
    (childrenFrame : after children = before children)
    (parentFrame : ∀ address entries order, before address = some (.dictionary entries order) → after address = before address)
    (attributeFrame : readAttribute after (.reference tree) "pred" = readAttribute before (.reference tree) "pred") :
    SourceRebuildTreeRowDomain after tree children candidate := by
  obtain ⟨value,read⟩ := domain.childKey
  obtain ⟨view,parent,entry⟩ := domain.parentRow
  let next : ParentDictionaryView after (.reference tree) :=
    ⟨view.address,view.entries,view.order,(parentFrame _ _ _ view.dictionary).trans view.dictionary,
      attributeFrame.trans view.fieldRead⟩
  exact ⟨⟨value,by simpa only [readSubscript,childrenFrame] using read⟩,⟨next,parent,entry⟩⟩

theorem sourceRebuildVisitedInsert_treeRowDomain {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {candidate : Int} {receiver value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : visitedInsert before.heap receiver value = some after) :
    SourceRebuildTreeRowDomain after tree children candidate := by
  rcases rebuildVisitedInsert_primitive run with same | mutation
  · simpa only [same] using domain
  · have dictionaries : ∀ address entries order, before.heap address = some (.dictionary entries order) → after address = before.heap address := by
      intro address entries order typed
      cases mutation with
      | change actual => exact replaceObject_other _ _ _ _ (by intro same; rw [same,actual] at typed; cases typed)
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have same : address = children := Value.reference.inj reference.symm
    subst address
    obtain ⟨attributes,keys,attributeTyped⟩ := storage.core.fields.attributes
    exact domain_frames domain (dictionaries _ _ _ typed) dictionaries
      (by simp only [readAttribute,setMutation_attributeFrame attributeTyped mutation])

theorem sourceRebuildTreeRowDomain_treeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (frame : OwnedTreeFrame before after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  obtain ⟨value,read⟩ := domain.childKey
  obtain ⟨view,parent,entry⟩ := domain.parentRow
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) view.fieldRead
  have childOwned := childRegistry_dictionaryOwned storage.core.children
  have childFrame := (frame children .childDictionary childOwned rfl).1
  let next : ParentDictionaryView after.heap (.reference tree) :=
    ⟨view.address,view.entries,view.order,(frame _ .parentDictionary parentOwned rfl).1.trans view.dictionary,
      (ownedTreeFrame_attribute frame storage.core.fields.owned "pred").trans view.fieldRead⟩
  exact ⟨⟨value,by simpa only [readSubscript,childFrame] using read⟩,⟨next,parent,entry⟩⟩

theorem sourceRebuildEnterClock_treeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph visited : Nat} {node time candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  cases run with
  | enter visit interval reverseWrite =>
    have visitedDomain := sourceRebuildVisitedInsert_treeRowDomain storage domain visit
    have visitedStorage := maintainedHistory_projection storage (rebuildVisitedInsert_history visit)
    obtain ⟨clock⟩ := visitedStorage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalOwned := clock.intervalOwned
    rw [← same] at intervalOwned
    have intervalDomain := sourceRebuildTreeRowDomain_treeFrame visitedStorage visitedDomain
      (nodeClock_intervalStore_treeFrame visitedStorage.core.live intervalOwned interval)
    have intervalStorage := maintainedStorage_intervalStore visitedStorage interval
    exact sourceRebuildTreeRowDomain_treeFrame intervalStorage intervalDomain
      (nodeClock_reverseWrite_treeFrame intervalStorage reverseWrite)

theorem sourceRebuildPrepare_treeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime candidate : Int} {pre prepared : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  cases run with
  | fresh pending clock iterator =>
    have enteredDomain := sourceRebuildEnterClock_treeRowDomain storage domain clock
    have enteredStorage := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildTreeRowDomain_treeFrame enteredStorage enteredDomain
        (ownedTreeFrame_allocation enteredStorage.core.live allocate)
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildTreeRowDomain_treeFrame enteredStorage enteredDomain
        (ownedTreeFrame_allocation enteredStorage.core.live allocate)
  | resume initialized => exact domain

end LNF.Reducible.DfsD3
