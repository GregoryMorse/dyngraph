module

public import LNF.Reducible.SourceDfsHeapMutation

public section

/-! Literal Tree add/remove prefixes up to the optional depth/check suffix.
    All source guards are retained. Normal primitive results are their actual
    constructed heap mutations, not desired postconditions. The optional
    integer level writes and readonly validation are refined separately. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

structure ParentDictionaryView (heap : Heap) (tree : Value) where
  address : Nat
  entries : Int → Option Value
  order : List Int
  dictionary : heap address = some (.dictionary entries order)
  fieldRead : readAttribute heap tree "pred" = some (.reference address)

@[expose] def parentDictionary_afterArray {heap after : Heap} {tree : Value}
    (view : ParentDictionaryView heap tree) (run : ArrayMutation heap after) :
    ParentDictionaryView after tree where
  address := view.address
  entries := view.entries
  order := view.order
  dictionary := (arrayMutation_dictionary heap after run _ _ _ view.dictionary).trans view.dictionary
  fieldRead := (arrayMutation_attribute_read heap after run tree "pred").trans view.fieldRead

@[expose] def parentDictionary_afterWrite {heap after : Heap} {tree : Value}
    (view : ParentDictionaryView heap tree) (key : Int) (value : Value)
    (run : dictionaryWrite heap (.reference view.address) key value = some after) :
    ParentDictionaryView after tree where
  address := view.address
  entries := fun index => if index = key then some value else view.entries index
  order := if view.entries key = none then view.order ++ [key] else view.order
  dictionary := dictionaryWrite_dictionary heap after view.address view.entries view.order key value
    view.dictionary run
  fieldRead := (dictionaryWrite_attribute_read heap after _ key value tree "pred" run).trans view.fieldRead

theorem parentDictionary_lookup {heap : Heap} {tree : Value}
    (view : ParentDictionaryView heap tree) (key : Int) :
    readSubscript heap (.reference view.address) (.integer key) = view.entries key := by
  simp [readSubscript, view.dictionary]

structure TreeRemoveHeader (heap : Heap) (tree : Value) (x y root : Int) where
  successorDictionary : Value
  children : Value
  successorRead : readAttribute heap tree "succ" = some successorDictionary
  childrenRead : readSubscript heap successorDictionary (.integer x) = some children
  member : arrayContains heap children (.integer y) = some true
  rootRead : readAttribute heap tree "virtual_root" = some (.integer root)

inductive TreeRemoveCoreRun (heap : Heap) (tree : Value) (x y root : Int) : Heap → Prop where
  | virtualSkip {rootChildren : Value} (header : TreeRemoveHeader heap tree x y root)
      (virtual : x = root) (rootRead : readAttribute heap tree "root_succ" = some rootChildren)
      (absent : arrayContains heap rootChildren (.integer y) = some false) :
      TreeRemoveCoreRun heap tree x y root heap
  | virtualErase {rootChildren : Value} {after : Heap} (header : TreeRemoveHeader heap tree x y root)
      (virtual : x = root) (rootRead : readAttribute heap tree "root_succ" = some rootChildren)
      (present : arrayContains heap rootChildren (.integer y) = some true)
      (erase : arrayRemove heap rootChildren (.integer y) = some after) :
      TreeRemoveCoreRun heap tree x y root after
  | real {rootChildren dictionary : Value} {h1 h2 after : Heap}
      (header : TreeRemoveHeader heap tree x y root) (nonVirtual : x ≠ root)
      (rootRead : readSubscript heap header.successorDictionary (.integer root) = some rootChildren)
      (append : arrayAppend heap rootChildren (.integer y) = some h1)
      (erase : arrayRemove h1 header.children (.integer y) = some h2)
      (parentRead : readAttribute h2 tree "pred" = some dictionary)
      (assign : dictionaryWrite h2 dictionary y (.integer root) = some after) :
      TreeRemoveCoreRun heap tree x y root after

structure TreeAddHeader (heap : Heap) (tree : Value) (y root : Int) where
  parentDictionary : Value
  parentRead : readAttribute heap tree "pred" = some parentDictionary
  rootRead : readAttribute heap tree "virtual_root" = some (.integer root)
  unparented : readSubscript heap parentDictionary (.integer y) = some (.integer root)

inductive TreeAddCoreRun (heap : Heap) (tree : Value) (x y root : Int) : Heap → Prop where
  | virtualAppend {rootChildren : Value} {after : Heap} (header : TreeAddHeader heap tree y root)
      (virtual : x = root) (rootRead : readAttribute heap tree "root_succ" = some rootChildren)
      (append : arrayAppend heap rootChildren (.integer y) = some after) :
      TreeAddCoreRun heap tree x y root after
  | real {successorDictionary rootChildren children dictionary : Value} {h1 h2 after : Heap}
      (header : TreeAddHeader heap tree y root) (nonVirtual : x ≠ root)
      (successorRead : readAttribute heap tree "succ" = some successorDictionary)
      (rootRead : readSubscript heap successorDictionary (.integer root) = some rootChildren)
      (erase : arrayRemove heap rootChildren (.integer y) = some h1)
      (childrenRead : readSubscript h1 successorDictionary (.integer x) = some children)
      (append : arrayAppend h1 children (.integer y) = some h2)
      (parentRead : readAttribute h2 tree "pred" = some dictionary)
      (assign : dictionaryWrite h2 dictionary y (.integer x) = some after) :
      TreeAddCoreRun heap tree x y root after

theorem treeRemoveCore_parent {heap after : Heap} {tree : Value} (x y root : Int)
    (view : ParentDictionaryView heap tree) (run : TreeRemoveCoreRun heap tree x y root after) :
    ∃ next : ParentDictionaryView after tree, next.address = view.address ∧
      ∀ key, next.entries key =
        if x = root then view.entries key else if key = y then some (.integer root) else view.entries key := by
  cases run with
  | virtualSkip header virtual rootRead absent =>
    exact ⟨view, rfl, by intro key; simp [virtual]⟩
  | virtualErase header virtual rootRead present erase =>
    exact ⟨parentDictionary_afterArray view (arrayRemove_mutation _ _ _ _ erase), rfl,
      by intro key; simp [parentDictionary_afterArray, virtual]⟩
  | @real rootChildren dictionary h1 h2 after header nonVirtual rootRead append erase parentRead assign =>
    let v1 := parentDictionary_afterArray view (arrayAppend_mutation _ _ _ _ append)
    let v2 := parentDictionary_afterArray v1 (arrayRemove_mutation _ _ _ _ erase)
    have same : dictionary = .reference v2.address := Option.some.inj (parentRead.symm.trans v2.fieldRead)
    rw [same] at assign
    exact ⟨parentDictionary_afterWrite v2 y (.integer root) assign, rfl,
      by intro key; simp [parentDictionary_afterWrite, parentDictionary_afterArray, v2, v1, nonVirtual]⟩

theorem treeAddCore_parent {heap after : Heap} {tree : Value} (x y root : Int)
    (view : ParentDictionaryView heap tree) (run : TreeAddCoreRun heap tree x y root after) :
    ∃ next : ParentDictionaryView after tree, next.address = view.address ∧
      ∀ key, next.entries key = if key = y then some (.integer x) else view.entries key := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    have same : header.parentDictionary = .reference view.address :=
      Option.some.inj (header.parentRead.symm.trans view.fieldRead)
    have atTarget : view.entries y = some (.integer x) := by
      have guarded := header.unparented
      rw [same, parentDictionary_lookup view y] at guarded
      simpa [virtual] using guarded
    refine ⟨parentDictionary_afterArray view (arrayAppend_mutation _ _ _ _ append), rfl, ?_⟩
    intro key
    by_cases target : key = y
    · subst key
      simpa [parentDictionary_afterArray] using atTarget
    · simp [parentDictionary_afterArray, target]
  | @real successorDictionary rootChildren children dictionary h1 h2 after header nonVirtual
      successorRead rootRead erase childrenRead append parentRead assign =>
    let v1 := parentDictionary_afterArray view (arrayRemove_mutation _ _ _ _ erase)
    let v2 := parentDictionary_afterArray v1 (arrayAppend_mutation _ _ _ _ append)
    have same : dictionary = .reference v2.address := Option.some.inj (parentRead.symm.trans v2.fieldRead)
    rw [same] at assign
    exact ⟨parentDictionary_afterWrite v2 y (.integer x) assign, rfl,
      by intro key; simp [parentDictionary_afterWrite, parentDictionary_afterArray, v2, v1]⟩

theorem treeInitialReparentCore_parent {heap detached after : Heap} {tree : Value}
    (oldParent x y root : Int) (view : ParentDictionaryView heap tree)
    (remove : TreeRemoveCoreRun heap tree oldParent y root detached)
    (add : TreeAddCoreRun detached tree x y root after) :
    ∃ next : ParentDictionaryView after tree, next.address = view.address ∧
      ∀ key, next.entries key = if key = y then some (.integer x) else view.entries key := by
  obtain ⟨middle, address1, values1⟩ := treeRemoveCore_parent oldParent y root view remove
  obtain ⟨next, address2, values2⟩ := treeAddCore_parent x y root middle add
  refine ⟨next, address2.trans address1, ?_⟩
  intro key
  rw [values2 key]
  by_cases target : key = y
  · simp [target]
  · simp [target, values1 key]

end LNF.Reducible.DfsD3
