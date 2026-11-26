module

public import LNF.Reducible.SourceDfsOrderedTreePrimitives

public section

/-! Actual default add_edge_first/add_edge_after branches. Virtual source
    inserts in root_succ, removes from root's succ and re-reads that succ before
    insertion, then RETURNS before suffix guards. Real source writes parent. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceDefaultOrderedTreeAddRun (method : OrderedTreeInsertion) (heap : Heap)
    (tree : Nat) (source target root : Int) : Heap → Prop where
  | virtualReturn {first removed after : Heap} {rootList dictionary1 children1 dictionary2 children2 : Value}
      (header : TreeAddHeader heap (.reference tree) target root) (virtual : source = root)
      (rootField : readAttribute heap (.reference tree) "root_succ" = some rootList)
      (firstInsert : orderedTreeInsert heap rootList method target = some first)
      (firstSuccessors : readAttribute first (.reference tree) "succ" = some dictionary1)
      (firstChildren : readSubscript first dictionary1 (.integer source) = some children1)
      (erase : arrayRemove first children1 (.integer target) = some removed)
      (secondSuccessors : readAttribute removed (.reference tree) "succ" = some dictionary2)
      (secondChildren : readSubscript removed dictionary2 (.integer source) = some children2)
      (secondInsert : orderedTreeInsert removed children2 method target = some after) :
      SourceDefaultOrderedTreeAddRun method heap tree source target root after
  | realReturn {removed inserted after : Heap} {dictionary1 rootChildren dictionary2 children parents : Value}
      (header : TreeAddHeader heap (.reference tree) target root) (nonVirtual : source ≠ root)
      (firstSuccessors : readAttribute heap (.reference tree) "succ" = some dictionary1)
      (rootRead : readAttribute heap (.reference tree) "virtual_root" = some (.integer root))
      (rootLookup : readSubscript heap dictionary1 (.integer root) = some rootChildren)
      (erase : arrayRemove heap rootChildren (.integer target) = some removed)
      (secondSuccessors : readAttribute removed (.reference tree) "succ" = some dictionary2)
      (sourceLookup : readSubscript removed dictionary2 (.integer source) = some children)
      (insert : orderedTreeInsert removed children method target = some inserted)
      (parentField : readAttribute inserted (.reference tree) "pred" = some parents)
      (parentWrite : dictionaryWrite inserted parents target (.integer source) = some after)
      (depthFalse : readAttribute after (.reference tree) "use_depth" = some (.boolean false))
      (checkFalse : readAttribute after (.reference tree) "check_validity" = some (.boolean false)) :
      SourceDefaultOrderedTreeAddRun method heap tree source target root after

theorem sourceOrderedTreeAdd_maintainedHistory {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree source target root after) :
    MaintainedBackendHistory tree children intervals reverse graph before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    exact .array (orderedTreeInsert_mutation firstInsert)
      (.array (arrayRemove_mutation _ _ _ _ erase) (.array (orderedTreeInsert_mutation secondInsert) (.done _)))
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have first := arrayRemove_mutation _ _ _ _ erase
    have second := orderedTreeInsert_mutation insert
    have current := maintainedStorage_array (maintainedStorage_array storage first) second
    obtain ⟨address, reference, owned⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) _ parentField
    rw [reference] at parentWrite
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType parentWrite
    exact .array first (.array second (.otherWrite typed owned MaintainedAuxiliaryRole.parent parentWrite (.done _)))

theorem sourceOrderedTreeAdd_maintained {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree source target root after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceOrderedTreeAdd_maintainedHistory storage run)

theorem sourceOrderedTreeAdd_attributeFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    {attributes : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap tree = some (.attributes attributes order))
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree source target root after) :
    after tree = before.heap tree := maintainedHistory_attributeFrame typed (sourceOrderedTreeAdd_maintainedHistory storage run)

end LNF.Reducible.DfsD3
