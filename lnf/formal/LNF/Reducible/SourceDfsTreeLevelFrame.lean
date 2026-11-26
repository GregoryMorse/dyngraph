module

public import LNF.Reducible.SourceDfsTreeCore

public section

/-! The optional Tree depth suffix writes only integer values to `level`.
    The root's parent dictionary entry is Python None. This derives that a
    represented integer level dictionary cannot alias the parent dictionary.
    The footprint run admits arbitrary finite level writes, so the frame does
    not need an assumed correct depth, validation result or desired after-state.
    Readonly checkTreeValid actions need no mutation step. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

@[expose] def NoNilDictionary (heap : Heap) (receiver : Value) : Prop :=
  ∃ address entries order, receiver = .reference address ∧
    heap address = some (.dictionary entries order) ∧
    ∀ key, entries key ≠ some .none

theorem dictionaryWrite_noNil {heap after : Heap} {receiver : Value} (key : Int)
    (value : Value) (nonnull : value ≠ .none) (before : NoNilDictionary heap receiver)
    (run : dictionaryWrite heap receiver key value = some after) : NoNilDictionary after receiver := by
  obtain ⟨address, entries, order, rfl, read, typed⟩ := before
  refine ⟨address, (fun index => if index = key then some value else entries index),
    (if entries key = none then order ++ [key] else order), rfl,
    dictionaryWrite_dictionary heap after address entries order key value read run, ?_⟩
  intro index
  by_cases selected : index = key
  · simpa [selected] using nonnull
  · simpa [selected] using typed index

theorem dictionaryWrite_nil_anchor_frame {heap after : Heap} {tree receiver : Value}
    (view : ParentDictionaryView heap tree) (root key : Int) (value : Value)
    (anchor : view.entries root = some .none) (foreign : NoNilDictionary heap receiver)
    (run : dictionaryWrite heap receiver key value = some after) :
    after view.address = heap view.address := by
  obtain ⟨address, entries, order, receiverEqual, read, typed⟩ := foreign
  have separate : view.address ≠ address := by
    intro same
    have sameObjects := read.symm.trans (by simpa [same] using view.dictionary)
    have sameEntries : entries = view.entries := by
      cases sameObjects
      rfl
    apply typed root
    simpa [sameEntries] using anchor
  rw [receiverEqual] at run
  simp only [dictionaryWrite, read, Option.some.injEq] at run
  cases run
  exact replaceObject_other _ _ _ _ separate

def parentDictionary_afterLevelWrite {heap after : Heap} {tree receiver : Value}
    (view : ParentDictionaryView heap tree) (root key : Int) (value : Value)
    (anchor : view.entries root = some .none) (foreign : NoNilDictionary heap receiver)
    (run : dictionaryWrite heap receiver key value = some after) :
    ParentDictionaryView after tree where
  address := view.address
  entries := view.entries
  order := view.order
  dictionary := (dictionaryWrite_nil_anchor_frame view root key value anchor foreign run).trans view.dictionary
  fieldRead := (dictionaryWrite_attribute_read heap after receiver key value tree "pred" run).trans view.fieldRead

@[expose] def LevelDictionaryTyped (heap : Heap) (tree : Value) : Prop :=
  ∀ receiver, readAttribute heap tree "level" = some receiver → NoNilDictionary heap receiver

inductive TreeLevelWriteRun (tree : Value) : Heap → Heap → Prop where
  | done (heap : Heap) : TreeLevelWriteRun tree heap heap
  | write {heap : Heap} {receiver : Value} {key value : Int} {middle after : Heap}
      (fieldRead : readAttribute heap tree "level" = some receiver)
      (write : dictionaryWrite heap receiver key (.integer value) = some middle)
      (rest : TreeLevelWriteRun tree middle after) : TreeLevelWriteRun tree heap after

theorem treeLevelWriteRun_parent {heap after : Heap} {tree : Value}
    (root : Int) (view : ParentDictionaryView heap tree)
    (anchor : view.entries root = some .none) (typed : LevelDictionaryTyped heap tree)
    (run : TreeLevelWriteRun tree heap after) :
    ∃ next : ParentDictionaryView after tree,
      next.address = view.address ∧ next.entries = view.entries := by
  induction run with
  | done heap => exact ⟨view, rfl, rfl⟩
  | @write heap receiver key value middle after fieldRead write rest ih =>
    have foreign := typed receiver fieldRead
    let current := parentDictionary_afterLevelWrite view root key (.integer value) anchor foreign write
    have middleTyped : LevelDictionaryTyped middle tree := by
      intro other read
      have beforeRead := (dictionaryWrite_attribute_read _ _ receiver key (.integer value) tree "level" write)
      rw [beforeRead] at read
      have same : other = receiver := Option.some.inj (read.symm.trans fieldRead)
      subst other
      exact dictionaryWrite_noNil key (.integer value) (by intro impossible; cases impossible) foreign write
    obtain ⟨next, addressEqual, valuesEqual⟩ := ih current anchor middleTyped
    exact ⟨next, addressEqual, valuesEqual⟩

end LNF.Reducible.DfsD3
