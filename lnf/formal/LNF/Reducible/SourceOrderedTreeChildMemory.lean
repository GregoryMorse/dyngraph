module

public import LNF.Reducible.SourceOrderedChildrenConsistency

public section

/-! BOTH literal ordered Tree add branches produce current child rows and
    parent dictionary outputs. Virtual source keeps separate root_succ writes
    and actual succ re-reads; real source retains exact parent assignment. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceOrderedTreeAdd_childMemory [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {root source target : N} {method : OrderedTreeInsertion}
    (memory : ChildMemory owners heap layout children)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (run : SourceDefaultOrderedTreeAddRun method heap layout.tree (layout.label source) (layout.label target) (layout.label root) after) :
    ∃ index, ChildMemory owners after layout (orderedAddCoreChildren layout children root source target index) ∧
      (source = root → .integer (layout.label target) ∈ children root) := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    have same := layout.label_injective virtual
    subst source
    obtain ⟨address,reference,owned⟩ := rootOwner _ rootField
    rw [reference] at firstInsert
    have first := childMemory_afterRootOrderedInsert memory owned firstInsert
    have dictionary1 := Option.some.inj (firstSuccessors.symm.trans first.fieldRead)
    rw [dictionary1] at firstChildren
    have cell1 := Option.some.inj (firstChildren.symm.trans (first.cellRead root))
    rw [cell1] at erase
    have member : .integer (layout.label target) ∈ children root := by
      by_cases present : .integer (layout.label target) ∈ children root
      · exact present
      · simp [arrayRemove,first.arrays root,present] at erase
    have second := childMemory_afterRemove first root (.integer (layout.label target)) erase
    have dictionary2 := Option.some.inj (secondSuccessors.symm.trans second.fieldRead)
    rw [dictionary2] at secondChildren
    have cell2 := Option.some.inj (secondChildren.symm.trans (second.cellRead root))
    rw [cell2] at secondInsert
    obtain ⟨index,observed,third⟩ := childMemory_afterOrderedInsert second root secondInsert
    exact ⟨index,by simpa [orderedAddCoreChildren] using third,fun _ => member⟩
  | @realReturn removed inserted afterHeap dictionary1 rootChildren dictionary2 sourceChildren parents header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have same1 := Option.some.inj (firstSuccessors.symm.trans memory.fieldRead)
    rw [same1] at rootLookup
    have rootCell := Option.some.inj (rootLookup.symm.trans (memory.cellRead root))
    rw [rootCell] at erase
    have first := childMemory_afterRemove memory root (.integer (layout.label target)) erase
    have same2 := Option.some.inj (secondSuccessors.symm.trans first.fieldRead)
    rw [same2] at sourceLookup
    have sourceCell := Option.some.inj (sourceLookup.symm.trans (first.cellRead source))
    rw [sourceCell] at insert
    obtain ⟨index,observed,second⟩ := childMemory_afterOrderedInsert first source insert
    have parentFieldFrame : readAttribute inserted (.reference layout.tree) "pred" = readAttribute heap (.reference layout.tree) "pred" :=
      (arrayMutation_attribute_read _ _ (orderedTreeInsert_mutation insert) _ "pred").trans
        (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) _ "pred")
    obtain ⟨address,reference,owned⟩ := parentOwner _ (parentFieldFrame.symm.trans parentField)
    rw [reference] at parentWrite
    have third := childMemory_afterDictionaryWrite second owned (by intro impossible; cases impossible) parentWrite
    exact ⟨index,by simpa [orderedAddCoreChildren] using third,
      fun same => False.elim (nonVirtual (congrArg layout.label same))⟩

theorem sourceOrderedTreeAdd_parent {heap after : Heap} {tree : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (view : ParentDictionaryView heap (.reference tree))
    (run : SourceDefaultOrderedTreeAddRun method heap tree source target root after) :
    ∃ next : ParentDictionaryView after (.reference tree), next.address = view.address ∧
      ∀ key, next.entries key = if key = target then some (.integer source) else view.entries key := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    have same : header.parentDictionary = .reference view.address := Option.some.inj (header.parentRead.symm.trans view.fieldRead)
    have atTarget : view.entries target = some (.integer source) := by
      have guarded := header.unparented
      rw [same,parentDictionary_lookup view target] at guarded
      simpa [virtual] using guarded
    let first := parentDictionary_afterArray view (orderedTreeInsert_mutation firstInsert)
    let second := parentDictionary_afterArray first (arrayRemove_mutation _ _ _ _ erase)
    let third := parentDictionary_afterArray second (orderedTreeInsert_mutation secondInsert)
    refine ⟨third,rfl,?_⟩
    intro key
    by_cases selected : key = target
    · subst key
      simpa [third,second,first,parentDictionary_afterArray] using atTarget
    · simp [third,second,first,parentDictionary_afterArray,selected]
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    let first := parentDictionary_afterArray view (arrayRemove_mutation _ _ _ _ erase)
    let second := parentDictionary_afterArray first (orderedTreeInsert_mutation insert)
    have same := Option.some.inj (parentField.symm.trans second.fieldRead)
    rw [same] at parentWrite
    exact ⟨parentDictionary_afterWrite second target (.integer source) parentWrite,rfl,
      by intro key; simp [parentDictionary_afterWrite,parentDictionary_afterArray,first,second]⟩

theorem sourceOrderedTreeAdd_levelTyped {heap after : Heap} {tree : Nat} {source target root : Int} {method : OrderedTreeInsertion}
    (view : ParentDictionaryView heap (.reference tree)) (anchor : view.entries root = some .none)
    (typed : LevelDictionaryTyped heap (.reference tree))
    (run : SourceDefaultOrderedTreeAddRun method heap tree source target root after) : LevelDictionaryTyped after (.reference tree) := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    exact arrayMutation_levelTyped (orderedTreeInsert_mutation secondInsert)
      (arrayMutation_levelTyped (arrayRemove_mutation _ _ _ _ erase) (arrayMutation_levelTyped (orderedTreeInsert_mutation firstInsert) typed))
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    let first := parentDictionary_afterArray view (arrayRemove_mutation _ _ _ _ erase)
    let second := parentDictionary_afterArray first (orderedTreeInsert_mutation insert)
    have same := Option.some.inj (parentField.symm.trans second.fieldRead)
    rw [same] at parentWrite
    exact parentWrite_levelTyped second root target (.integer source) anchor
      (arrayMutation_levelTyped (orderedTreeInsert_mutation insert) (arrayMutation_levelTyped (arrayRemove_mutation _ _ _ _ erase) typed)) parentWrite

end LNF.Reducible.DfsD3
