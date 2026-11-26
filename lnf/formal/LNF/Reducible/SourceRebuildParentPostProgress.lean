module

public import LNF.Reducible.SourceWholeRebuildParentExit

public section

/-! A completed child's concrete parent is still unfinished or has a later
post stamp. Exit writes are handled from BEFORE parent-open observations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildParentPostProgress (heap : Heap) (parents intervals : Nat) : Prop :=
  ∀ child parent stamp,
    readSubscript heap (.reference parents) (.integer child) = some (.integer parent) →
    SourceIntervalPostAt heap intervals child stamp →
    SourceRebuildUnfinishedPost heap intervals parent ∨
      ∃ parentStamp, SourceIntervalPostAt heap intervals parent parentStamp ∧ stamp < parentStamp

theorem sourceRebuildParentPostProgress_ofFrames {heap after : Heap} {parents intervals : Nat}
    (progress : SourceRebuildParentPostProgress heap parents intervals)
    (parentFrame : after parents = heap parents)
    (postFrame : ∀ node stamp, SourceIntervalPostAt after intervals node stamp ↔
      SourceIntervalPostAt heap intervals node stamp)
    (openFrame : ∀ node, SourceRebuildUnfinishedPost heap intervals node →
      SourceRebuildUnfinishedPost after intervals node) :
    SourceRebuildParentPostProgress after parents intervals := by
  intro child parent stamp parentRead post
  have oldRead : readSubscript heap (.reference parents) (.integer child) = some (.integer parent) := by
    simpa only [readSubscript,parentFrame] using parentRead
  rcases progress child parent stamp oldRead ((postFrame child stamp).mp post) with unfinished | completed
  · exact Or.inl (openFrame parent unfinished)
  · obtain ⟨parentStamp,parentPost,strict⟩ := completed
    exact Or.inr ⟨parentStamp,(postFrame parent parentStamp).mpr parentPost,strict⟩

theorem sourceRebuildExitClock_parentPostProgress {before after : OwnedHeap}
    {tree children intervals reverse graph parents : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (parentOpen : ∀ parent,
      readSubscript before.heap (.reference parents) (.integer node) = some (.integer parent) →
      SourceRebuildUnfinishedPost before.heap intervals parent ∧ parent ≠ node)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildParentPostProgress after.heap parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  obtain ⟨treeFrame,setFrame⟩ := sourceRebuildExitClock_treeSetFrames storage run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  intro child parent stamp parentRead post
  have oldRead : readSubscript before.heap (.reference parents) (.integer child) = some (.integer parent) := by
    simpa only [readSubscript,parentFrame] using parentRead
  by_cases childSame : child = node
  · subst child
    obtain ⟨unfinished,different⟩ := parentOpen parent oldRead
    exact Or.inl (sourceRebuildExitClock_preservesOtherUnfinishedPost storage different run unfinished)
  · have oldPost := (sourceRebuildExitClock_otherPostAt_iff storage shape childSame run).mp post
    by_cases parentSame : parent = node
    · subst parent
      exact Or.inr ⟨time,(sourceRebuildExitClock_nodePostAt_iff storage shape run).mpr rfl,
        sourceIntervalPostAt_below shape oldPost⟩
    · rcases progress child parent stamp oldRead oldPost with unfinished | completed
      · exact Or.inl (sourceRebuildExitClock_preservesOtherUnfinishedPost storage parentSame run unfinished)
      · obtain ⟨parentStamp,parentPost,strict⟩ := completed
        exact Or.inr ⟨parentStamp,(sourceRebuildExitClock_otherPostAt_iff storage shape parentSame run).mpr parentPost,strict⟩

theorem sourceRebuildNext_parentPostProgress {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceRebuildParentPostProgress after parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned run
  exact sourceRebuildParentPostProgress_ofFrames progress (treeFrame parents .parentDictionary parentOwned rfl).1
    (fun _ _ => sourceRebuildNext_postAt_iff storage owned run)
    (fun _ unfinished => (sourceRebuildNext_unfinishedPost_iff storage owned run).mpr unfinished)

theorem sourceRebuildPop_parentPostProgress {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph parents stack : Nat}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (stackOwned : before.owners stack = some privateStackRole)
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceRebuildParentPostProgress after parents intervals := by
  exact sourceRebuildParentPostProgress_ofFrames progress
    (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ parentTyped)
    (fun _ _ => sourceRebuildPop_postAt_iff storage stackOwned run)
    (fun _ unfinished => (sourceRebuildPop_unfinishedPost_iff storage stackOwned run).mpr unfinished)

theorem sourceRebuildAllocation_parentPostProgress {before after : OwnedHeap}
    {tree children intervals reverse graph parents allocated : Nat} {role : StorageRole} {object : Object}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (run : allocateOwned before allocated role object = some after) :
    SourceRebuildParentPostProgress after.heap parents intervals := by
  exact sourceRebuildParentPostProgress_ofFrames progress (allocateOwned_existingObjects run _ _ parentTyped)
    (fun _ _ => sourceRebuildAllocation_postAt_iff storage run)
    (fun _ unfinished => (sourceRebuildAllocation_unfinishedPost_iff storage run).mpr unfinished)

theorem sourceBackendSeed_parentPostProgress {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildParentPostProgress after.heap layout.parents intervals := by
  intro child parent stamp parentRead post
  have bound := sourceIntervalPostAt_below (sourceBackendSeed_intervalPayloadBelow (ceiling := stamp) run) post
  omega

end LNF.Reducible.DfsD3
