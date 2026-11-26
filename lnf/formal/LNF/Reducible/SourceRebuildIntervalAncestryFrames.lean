module

public import LNF.Reducible.SourceRebuildEnterIntervalAncestry

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceRebuildUnfinishedPost_noPostAt {heap : Heap} {intervals : Nat} {node stamp : Int}
    (unfinished : SourceRebuildUnfinishedPost heap intervals node)
    (completed : SourceIntervalPostAt heap intervals node stamp) : False := by
  obtain ⟨cell,start,read,array⟩ := unfinished
  obtain ⟨other,pre,otherRead,otherArray⟩ := completed
  have same := Value.reference.inj (Option.some.inj (read.symm.trans otherRead))
  subst other
  have impossible := array.symm.trans otherArray
  simp at impossible

theorem sourceIntervalAncestry_ofFrames {heap after : Heap} {parents intervals : Nat}
    (ancestry : SourceIntervalAncestry heap parents intervals)
    (edges : ∀ a b, sourceRebuildParentReadEdge heap parents a b → sourceRebuildParentReadEdge after parents a b)
    (entries : ∀ node stamp, SourceIntervalEntryAt after intervals node stamp → SourceIntervalEntryAt heap intervals node stamp)
    (posts : ∀ node stamp, SourceIntervalPostAt heap intervals node stamp → SourceIntervalPostAt after intervals node stamp) :
    SourceIntervalAncestry after parents intervals := by
  intro a b first second left right ordered inside
  exact reach_mono edges (ancestry a b first second (entries a first left) (entries b second right) ordered
    (fun stamp post => inside stamp (posts a stamp post)))

theorem sourceRebuildNext_intervalAncestry {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents index : Nat} {order : Option Nat}
    {pre : Value} {result : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (owned : order = none → ∀ address, pre = .reference address → before.owners address = some (.privateStorage 11))
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    SourceIntervalAncestry after parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  dsimp only at parentFrame
  exact sourceIntervalAncestry_ofFrames ancestry
    (fun _ _ edge => by simpa only [sourceRebuildParentReadEdge,readSubscript,parentFrame] using edge)
    (fun _ _ => (sourceRebuildNext_entryAt_iff storage owned run).mp)
    (fun _ _ => (sourceRebuildNext_postAt_iff storage owned run).mpr)

theorem sourceRebuildPop_intervalAncestry {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph parents stack : Nat}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (stackOwned : before.owners stack = some privateStackRole)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceIntervalAncestry after parents intervals := by
  have parentFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ parentTyped
  exact sourceIntervalAncestry_ofFrames ancestry
    (fun _ _ edge => by simpa only [sourceRebuildParentReadEdge,readSubscript,parentFrame] using edge)
    (fun _ _ => (sourceRebuildPop_entryAt_iff storage stackOwned run).mp)
    (fun _ _ => (sourceRebuildPop_postAt_iff storage stackOwned run).mpr)

theorem sourceRebuildAllocation_intervalAncestry {before after : OwnedHeap}
    {tree children intervals reverse graph parents allocated : Nat} {role : StorageRole} {object : Object}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (run : allocateOwned before allocated role object = some after) :
    SourceIntervalAncestry after.heap parents intervals := by
  have parentFrame := allocateOwned_existingObjects run _ _ parentTyped
  exact sourceIntervalAncestry_ofFrames ancestry
    (fun _ _ edge => by simpa only [sourceRebuildParentReadEdge,readSubscript,parentFrame] using edge)
    (fun _ _ => (sourceRebuildAllocation_entryAt_iff storage run).mp)
    (fun _ _ => (sourceRebuildAllocation_postAt_iff storage run).mpr)

theorem sourceRebuildExitClock_intervalAncestry {before after : OwnedHeap}
    {tree children intervals reverse graph parents : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (activeOpen : SourceRebuildUnfinishedPost before.heap intervals node)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceIntervalAncestry after.heap parents intervals := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  obtain ⟨treeFrame,setFrame⟩ := sourceRebuildExitClock_treeSetFrames storage run
  have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
  intro a b first second left right ordered inside
  have oldLeft := (sourceRebuildExitClock_entryAt_iff storage shape run).mp left
  have oldRight := (sourceRebuildExitClock_entryAt_iff storage shape run).mp right
  have oldInside : ∀ stamp, SourceIntervalPostAt before.heap intervals a stamp → second < stamp := by
    intro stamp post
    by_cases same : a = node
    · subst a
      exact False.elim (sourceRebuildUnfinishedPost_noPostAt activeOpen post)
    · exact inside stamp ((sourceRebuildExitClock_otherPostAt_iff storage shape same run).mpr post)
  exact sourceRebuildParentReadReach_frame (ancestry a b first second oldLeft oldRight ordered oldInside) parentFrame

theorem sourceBackendSeed_intervalAncestry {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceIntervalAncestry after.heap layout.parents intervals := by
  intro a b first second left right ordered inside
  have below := sourceIntervalEntryAt_below (sourceBackendSeed_intervalPayloadBelow (ceiling := first) run) left
  omega

end LNF.Reducible.DfsD3
