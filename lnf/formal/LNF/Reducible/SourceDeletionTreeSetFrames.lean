module

public import LNF.Reducible.SourceDeletionSetFrames

public section

/-! Literal default Tree, selector and clock operations preserve sets by
    actual non-set writes; no current semantic node/AF hierarchy premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem treeRemoveCore_setFrame {before after : Heap} {tree : Value} {source target root : Int}
    (run : TreeRemoveCoreRun before tree source target root after) : SetObjectFrame before after := by
  cases run with
  | virtualSkip => exact fun _ _ _ => rfl
  | virtualErase header virtual rootRead present erase => exact arrayMutation_setObjectFrame (arrayRemove_mutation _ _ _ _ erase)
  | real header nonVirtual rootRead append erase parentRead assign =>
    exact setObjectFrame_trans (arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append))
      (setObjectFrame_trans (arrayMutation_setObjectFrame (arrayRemove_mutation _ _ _ _ erase))
        (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation assign)))

theorem treeAddCore_setFrame {before after : Heap} {tree : Value} {source target root : Int}
    (run : TreeAddCoreRun before tree source target root after) : SetObjectFrame before after := by
  cases run with
  | virtualAppend header virtual rootRead append => exact arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append)
  | real header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    exact setObjectFrame_trans (arrayMutation_setObjectFrame (arrayRemove_mutation _ _ _ _ erase))
      (setObjectFrame_trans (arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append))
        (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation assign)))

theorem sourceTreeRemoveEdge_setFrame {before after : Heap} {tree : Nat} {source target root : Int}
    (run : SourceDefaultTreeRemoveEdgeRun before tree source target root after) : SetObjectFrame before after := by
  cases run with
  | returned body => exact treeRemoveCore_setFrame body

theorem sourceTreeAddEdge_setFrame {before after : Heap} {tree : Nat} {source target root : Int}
    (run : SourceDefaultTreeAddEdgeRun before tree source target root after) : SetObjectFrame before after := by
  cases run with
  | virtualReturn header virtual rootRead append => exact arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append)
  | realReturn different body => exact treeAddCore_setFrame body

theorem sourceOrderedTreeAdd_setFrame {before after : Heap} {tree : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (run : SourceDefaultOrderedTreeAddRun method before tree source target root after) : SetObjectFrame before after := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    exact setObjectFrame_trans (arrayMutation_setObjectFrame (orderedTreeInsert_mutation firstInsert))
      (setObjectFrame_trans (arrayMutation_setObjectFrame (arrayRemove_mutation _ _ _ _ erase))
        (arrayMutation_setObjectFrame (orderedTreeInsert_mutation secondInsert)))
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite =>
    exact setObjectFrame_trans (arrayMutation_setObjectFrame (arrayRemove_mutation _ _ _ _ erase))
      (setObjectFrame_trans (arrayMutation_setObjectFrame (orderedTreeInsert_mutation insert))
        (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation parentWrite)))

theorem sourceLocateNextTrigger_setFrame {before after : OwnedHeap}
    {tree children intervals reverse pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    SetObjectFrame before.heap after.heap := by
  cases run with
  | locate cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    exact setObjectFrame_trans (allocateOwned_setObjectFrame cacheAllocate)
      (setObjectFrame_trans (sourceTreeRemoveEdge_setFrame remove) (sourceOrderedTreeAdd_setFrame add))

theorem sourceDeletionClear_setFrame {before after : Heap} {tree array index : Nat} {node root : Int}
    (run : SourceDeletionClearRun tree node root array index before after) : SetObjectFrame before after := by
  induction run with
  | done => exact fun _ _ _ => rfl
  | step read remove tail ih => exact setObjectFrame_trans (sourceTreeRemoveEdge_setFrame remove) ih

theorem timestampRun_setFrame {before after : Heap} {intervals reverse : Value} {index : Nat} {node time : Int}
    (run : TimestampHeapRun intervals reverse node index time before after) : SetObjectFrame before after := by
  cases run with
  | write lookup slot reverseWrite =>
    exact setObjectFrame_trans (arrayMutation_setObjectFrame (arraySet_mutation slot))
      (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite))

theorem optionalTimestamp_setFrame {before after : OwnedHeap} {intervals reverse : Value} {index : Nat}
    {node time : Int} {enabled : Prop}
    (run : OptionalTimestampRun intervals reverse node index time enabled before after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | skip => exact fun _ _ _ => rfl
  | write enabled actual => exact timestampRun_setFrame actual

theorem sourceDeletionExitClock_setFrame {before after : OwnedHeap} {intervals reverse ci : Nat} {node time nextTime : Int}
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | skip => exact fun _ _ _ => rfl
  | write guardRead clock lowWrite => exact setObjectFrame_trans (timestampRun_setFrame clock) (arrayMutation_setObjectFrame (arraySet_mutation lowWrite))

end LNF.Reducible.DfsD3
