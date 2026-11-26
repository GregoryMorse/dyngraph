module

public import LNF.Reducible.SourceDfsTreeLevelFrame

public section

/-! Parent effects of complete Tree write footprints. Literal core guards
    and list operations are kept; arbitrary finite integer depth writes are
    admitted afterward. checkTreeValid is readonly. This footprint overapproximates
    optional control while preserving every possible actual source write.
    Level typing AFTER the core is derived from current input typing. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

theorem arrayMutation_noNil {heap after : Heap} {receiver : Value}
    (run : ArrayMutation heap after) (typed : NoNilDictionary heap receiver) :
    NoNilDictionary after receiver := by
  obtain ⟨address, entries, order, rfl, read, values⟩ := typed
  exact ⟨address, entries, order, rfl,
    (arrayMutation_dictionary heap after run address entries order read).trans read, values⟩

theorem arrayMutation_levelTyped {heap after : Heap} {tree : Value}
    (run : ArrayMutation heap after) (typed : LevelDictionaryTyped heap tree) :
    LevelDictionaryTyped after tree := by
  intro receiver fieldRead
  rw [arrayMutation_attribute_read heap after run tree "level"] at fieldRead
  exact arrayMutation_noNil run (typed receiver fieldRead)

theorem parentWrite_levelTyped {heap after : Heap} {tree : Value}
    (view : ParentDictionaryView heap tree) (root key : Int) (value : Value)
    (anchor : view.entries root = some .none) (typed : LevelDictionaryTyped heap tree)
    (run : dictionaryWrite heap (.reference view.address) key value = some after) :
    LevelDictionaryTyped after tree := by
  intro receiver fieldRead
  rw [dictionaryWrite_attribute_read heap after _ key value tree "level" run] at fieldRead
  obtain ⟨address, entries, order, receiverEqual, read, values⟩ := typed receiver fieldRead
  have separate : address ≠ view.address := by
    intro same
    have sameObjects := read.symm.trans (by simpa [same] using view.dictionary)
    have sameEntries : entries = view.entries := by cases sameObjects; rfl
    apply values root
    simpa [sameEntries] using anchor
  have actual := run
  simp only [dictionaryWrite, view.dictionary, Option.some.injEq] at actual
  cases actual
  refine ⟨address, entries, order, receiverEqual, ?_, values⟩
  exact (replaceObject_other _ _ _ _ separate).trans read

theorem treeRemoveCore_levelTyped {heap after : Heap} {tree : Value}
    (x y root : Int) (view : ParentDictionaryView heap tree)
    (anchor : view.entries root = some .none) (typed : LevelDictionaryTyped heap tree)
    (run : TreeRemoveCoreRun heap tree x y root after) : LevelDictionaryTyped after tree := by
  cases run with
  | virtualSkip header virtual rootRead absent => exact typed
  | virtualErase header virtual rootRead present erase =>
    exact arrayMutation_levelTyped (arrayRemove_mutation _ _ _ _ erase) typed
  | @real rootChildren dictionary h1 h2 after header nonVirtual rootRead append erase parentRead assign =>
    let a1 := arrayAppend_mutation _ _ _ _ append
    let a2 := arrayRemove_mutation _ _ _ _ erase
    let v1 := parentDictionary_afterArray view a1
    let v2 := parentDictionary_afterArray v1 a2
    have same : dictionary = .reference v2.address := Option.some.inj (parentRead.symm.trans v2.fieldRead)
    rw [same] at assign
    exact parentWrite_levelTyped v2 root y (.integer root) anchor
      (arrayMutation_levelTyped a2 (arrayMutation_levelTyped a1 typed)) assign

theorem treeAddCore_levelTyped {heap after : Heap} {tree : Value}
    (x y root : Int) (view : ParentDictionaryView heap tree)
    (anchor : view.entries root = some .none) (typed : LevelDictionaryTyped heap tree)
    (run : TreeAddCoreRun heap tree x y root after) : LevelDictionaryTyped after tree := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    exact arrayMutation_levelTyped (arrayAppend_mutation _ _ _ _ append) typed
  | @real successorDictionary rootChildren children dictionary h1 h2 after header nonVirtual
      successorRead rootRead erase childrenRead append parentRead assign =>
    let a1 := arrayRemove_mutation _ _ _ _ erase
    let a2 := arrayAppend_mutation _ _ _ _ append
    let v1 := parentDictionary_afterArray view a1
    let v2 := parentDictionary_afterArray v1 a2
    have same : dictionary = .reference v2.address := Option.some.inj (parentRead.symm.trans v2.fieldRead)
    rw [same] at assign
    exact parentWrite_levelTyped v2 root y (.integer x) anchor
      (arrayMutation_levelTyped a2 (arrayMutation_levelTyped a1 typed)) assign

inductive TreeRemoveWriteRun (heap : Heap) (tree : Value) (x y root : Int) : Heap → Prop where
  | run {core after : Heap} (body : TreeRemoveCoreRun heap tree x y root core)
      (depth : TreeLevelWriteRun tree core after) : TreeRemoveWriteRun heap tree x y root after

inductive TreeAddWriteRun (heap : Heap) (tree : Value) (x y root : Int) : Heap → Prop where
  | run {core after : Heap} (body : TreeAddCoreRun heap tree x y root core)
      (depth : TreeLevelWriteRun tree core after) : TreeAddWriteRun heap tree x y root after

theorem treeLevelWriteRun_typed {heap after : Heap} {tree : Value}
    (typed : LevelDictionaryTyped heap tree) (run : TreeLevelWriteRun tree heap after) :
    LevelDictionaryTyped after tree := by
  induction run with
  | done heap => exact typed
  | @write heap receiver key value middle after fieldRead write rest ih =>
    apply ih
    intro other read
    rw [dictionaryWrite_attribute_read _ _ receiver key (.integer value) tree "level" write] at read
    have same : other = receiver := Option.some.inj (read.symm.trans fieldRead)
    subst other
    exact dictionaryWrite_noNil key (.integer value) (by intro impossible; cases impossible)
      (typed receiver fieldRead) write

theorem treeRemoveWriteRun_parent {heap after : Heap} {tree : Value}
    (x y root : Int) (view : ParentDictionaryView heap tree)
    (realTarget : y ≠ root) (anchor : view.entries root = some .none)
    (typed : LevelDictionaryTyped heap tree) (run : TreeRemoveWriteRun heap tree x y root after) :
    (∃ next : ParentDictionaryView after tree, next.address = view.address ∧
      ∀ key, next.entries key =
        if x = root then view.entries key else if key = y then some (.integer root) else view.entries key) ∧
      LevelDictionaryTyped after tree := by
  cases run with
  | run body depth =>
    obtain ⟨coreView, address1, values1⟩ := treeRemoveCore_parent x y root view body
    have coreAnchor : coreView.entries root = some .none := by
      rw [values1 root]
      simp [Ne.symm realTarget, anchor]
    have coreTyped := treeRemoveCore_levelTyped x y root view anchor typed body
    obtain ⟨next, address2, values2⟩ := treeLevelWriteRun_parent root coreView coreAnchor coreTyped depth
    refine ⟨⟨next, address2.trans address1, ?_⟩, ?_⟩
    · intro key
      rw [values2]
      exact values1 key
    · exact treeLevelWriteRun_typed coreTyped depth

theorem treeAddWriteRun_parent {heap after : Heap} {tree : Value}
    (x y root : Int) (view : ParentDictionaryView heap tree)
    (realTarget : y ≠ root) (anchor : view.entries root = some .none)
    (typed : LevelDictionaryTyped heap tree) (run : TreeAddWriteRun heap tree x y root after) :
    ∃ next : ParentDictionaryView after tree, next.address = view.address ∧
      (∀ key, next.entries key = if key = y then some (.integer x) else view.entries key) := by
  cases run with
  | run body depth =>
    obtain ⟨coreView, address1, values1⟩ := treeAddCore_parent x y root view body
    have coreAnchor : coreView.entries root = some .none := by
      rw [values1 root]
      simp [Ne.symm realTarget, anchor]
    have coreTyped := treeAddCore_levelTyped x y root view anchor typed body
    obtain ⟨next, address2, values2⟩ := treeLevelWriteRun_parent root coreView coreAnchor coreTyped depth
    refine ⟨next, address2.trans address1, ?_⟩
    intro key
    rw [values2]
    exact values1 key

end LNF.Reducible.DfsD3
