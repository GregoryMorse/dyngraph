module

public import LNF.Reducible.SourceCallerDfsDictionaryTypes

public section

/-! Actual constructor dictionary types. Node and clock writes may change
    contents. No dummy graph, current parent map, or nil-value premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerTreeAddNode_dictionaryType {before after : OwnedHeap} {dictionary tree children cell : Nat} {node : Int}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | add allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    exact dictionaryType_arrayMutation
      (dictionaryType_dictionaryMutation
        (dictionaryType_dictionaryMutation (dictionaryType_allocate typed allocate) (dictionaryWrite_dictionaryMutation childAssign))
        (dictionaryWrite_dictionaryMutation parentAssign)) (arrayAppend_mutation _ _ _ _ append)

theorem sourceCallerAddNodeDfs_dictionaryType {before after : OwnedHeap} {dictionary tree children intervals reverse childCell intervalCell : Nat} {node : Int}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeType := sourceCallerTreeAddNode_dictionaryType typed treeNode
    have edgeType : ∃ entries order, edgeHeap dictionary = some (.dictionary entries order) := by
      cases edge with
      | virtualReturn header virtual rootRead append =>
        exact dictionaryType_arrayMutation nodeType (arrayAppend_mutation _ _ _ _ append)
      | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)
    exact dictionaryType_dictionaryMutation
      (dictionaryType_arrayMutation
        (dictionaryType_dictionaryMutation
          (dictionaryType_dictionaryMutation (dictionaryType_ownedArrayStore edgeType interval) (dictionaryWrite_dictionaryMutation first))
          (dictionaryWrite_dictionaryMutation second)) (arraySet_mutation slot)) (dictionaryWrite_dictionaryMutation last)

theorem sourceCallerInitDfsTupleRun_dictionaryTypes {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    (run : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  cases run with
  | initializeRun init allocate =>
    obtain ⟨parent,rev⟩ := sourceInitDfs_dictionaryTypes init
    exact ⟨dictionaryType_allocate parent allocate,dictionaryType_allocate rev allocate⟩

theorem sourceCallerInitDfsRootRun_dictionaryTypes {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  cases run with
  | root init operands addRoot =>
    obtain ⟨parent,rev⟩ := sourceCallerInitDfsTupleRun_dictionaryTypes init
    exact ⟨sourceCallerAddNodeDfs_dictionaryType parent addRoot,sourceCallerAddNodeDfs_dictionaryType rev addRoot⟩

theorem sourceCallerRootGraphRun_dictionaryType {before after : OwnedHeap} {dictionary graph cell : Nat} {root : Int}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerRootGraphRun root graph cell before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | construct set allocate => exact dictionaryType_allocate (dictionaryType_allocate typed set) allocate

theorem sourceRedSeqStateRun_dictionaryTypes {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout root before after) :
    (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap layout.reverse = some (.dictionary entries order)) := by
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    obtain ⟨parent,rev⟩ := sourceCallerInitDfsRootRun_dictionaryTypes dfs
    have rooted := sourceCallerInitDfsRootRun_result live dfs
    have privateMemory := sourceLnfInitRootRun_privateMemory rooted.1.live lnf
    exact ⟨dictionaryType_allocate
      (sourceCallerRootGraphRun_dictionaryType
        (sourceCallerRootGraphRun_dictionaryType (existingObjectFrame_dictionaryType parent privateMemory.objects) successors) predecessors) returnTuple,
      dictionaryType_allocate
      (sourceCallerRootGraphRun_dictionaryType
        (sourceCallerRootGraphRun_dictionaryType (existingObjectFrame_dictionaryType rev privateMemory.objects) successors) predecessors) returnTuple⟩

theorem dictionaryType_noneKey {heap : Heap} {dictionary : Nat}
    (typed : ∃ entries order, heap dictionary = some (.dictionary entries order)) :
    readSubscript heap (.reference dictionary) .none = none := by
  obtain ⟨entries,order,read⟩ := typed
  simp [readSubscript]

end LNF.Reducible.DfsD3
