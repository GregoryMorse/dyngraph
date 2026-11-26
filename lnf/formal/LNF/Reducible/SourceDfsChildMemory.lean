module

public import LNF.Reducible.SourceDfsTimestampHeapFrame
public import LNF.Reducible.SourceDfsTreeLevelFrame

public section

/-! Fixed current source pointers and owned child lists. A list operation
    constructs the changed ordered child view on its SAME output heap. The
    successor dictionary's actual object type is recorded, not inferred from
    successful subscript reads. No correct after-memory is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure ChildLayout (N : Type u) where
  label : N → Int
  label_injective : Function.Injective label
  tree : Nat
  dictionary : Nat
  cell : N → Nat

structure ChildMemory (owners : StorageOwners) (heap : Heap) (layout : ChildLayout N)
    (children : N → List Value) : Prop where
  fieldRead : readAttribute heap (.reference layout.tree) "succ" = some (.reference layout.dictionary)
  dictionaryTyped : ∃ entries order, heap layout.dictionary = some (.dictionary entries order)
  cellRead : ∀ node, readSubscript heap (.reference layout.dictionary) (.integer (layout.label node)) =
    some (.reference (layout.cell node))
  arrays : ∀ node, heap (layout.cell node) = some (.array (children node))
  treeOwned : owners layout.tree = some .treeAttributes
  dictionaryOwned : owners layout.dictionary = some .childDictionary
  cellsOwned : ∀ node, owners (layout.cell node) = some (.childList (layout.label node))

@[expose] def changedChildren [DecidableEq N] (children : N → List Value) (target : N)
    (values : List Value) : N → List Value := fun node => if node = target then values else children node

theorem childMemory_cells_separate {owners : StorageOwners} {heap : Heap} {layout : ChildLayout N}
    {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (first second : N) (different : first ≠ second) : layout.cell first ≠ layout.cell second := by
  apply storage_roles_separate owners _ _ _ _ (memory.cellsOwned first) (memory.cellsOwned second)
  intro same
  exact different (layout.label_injective (StorageRole.childList.inj same))

theorem arrayAppend_result {heap after : Heap} {address : Nat} {values : List Value} {value : Value}
    (read : heap address = some (.array values))
    (run : arrayAppend heap (.reference address) value = some after) :
    after = replaceObject heap address (.array (values ++ [value])) := by
  simpa only [arrayAppend, read, Option.some.injEq] using run.symm

theorem arrayRemove_result {heap after : Heap} {address : Nat} {values : List Value} {value : Value}
    (read : heap address = some (.array values))
    (run : arrayRemove heap (.reference address) value = some after) :
    after = replaceObject heap address (.array (values.erase value)) := by
  simp only [arrayRemove, read] at run
  split at run
  · exact Option.some.inj run.symm
  · cases run

theorem childMemory_afterCell [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value}
    (memory : ChildMemory owners heap layout children) (target : N) (values : List Value)
    (result : after = replaceObject heap (layout.cell target) (.array values)) :
    ChildMemory owners after layout (changedChildren children target values) := by
  have mutation : ArrayMutation heap after := by rw [result]; exact .change (memory.arrays target)
  obtain ⟨entries, order, dictionary⟩ := memory.dictionaryTyped
  have dictionaryFrame := arrayMutation_dictionary heap after mutation _ _ _ dictionary
  refine { fieldRead := (arrayMutation_attribute_read heap after mutation _ "succ").trans memory.fieldRead
           dictionaryTyped := ⟨entries, order, dictionaryFrame.trans dictionary⟩
           cellRead := ?_, arrays := ?_
           treeOwned := memory.treeOwned, dictionaryOwned := memory.dictionaryOwned
           cellsOwned := memory.cellsOwned }
  · intro node
    simpa only [readSubscript, dictionaryFrame] using memory.cellRead node
  · intro node
    by_cases same : node = target
    · subst node
      simp [result, replaceObject, changedChildren]
    · have separate := childMemory_cells_separate memory node target same
      simpa [result, replaceObject, separate, changedChildren, same] using memory.arrays node

theorem childMemory_afterAppend [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value}
    (memory : ChildMemory owners heap layout children) (target : N) (value : Value)
    (run : arrayAppend heap (.reference (layout.cell target)) value = some after) :
    ChildMemory owners after layout (changedChildren children target (children target ++ [value])) :=
  childMemory_afterCell memory target _ (arrayAppend_result (memory.arrays target) run)

theorem childMemory_afterRemove [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value}
    (memory : ChildMemory owners heap layout children) (target : N) (value : Value)
    (run : arrayRemove heap (.reference (layout.cell target)) value = some after) :
    ChildMemory owners after layout (changedChildren children target ((children target).erase value)) :=
  childMemory_afterCell memory target _ (arrayRemove_result (memory.arrays target) run)

structure ChildStorageFrame (heap after : Heap) (layout : ChildLayout N) : Prop where
  fieldRead : readAttribute after (.reference layout.tree) "succ" = readAttribute heap (.reference layout.tree) "succ"
  dictionary : after layout.dictionary = heap layout.dictionary
  arrays : ∀ node, after (layout.cell node) = heap (layout.cell node)

theorem childMemory_afterFrame {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (frame : ChildStorageFrame heap after layout) : ChildMemory owners after layout children := by
  obtain ⟨entries, order, dictionary⟩ := memory.dictionaryTyped
  refine { fieldRead := frame.fieldRead.trans memory.fieldRead
           dictionaryTyped := ⟨entries, order, frame.dictionary.trans dictionary⟩
           cellRead := ?_, arrays := ?_, treeOwned := memory.treeOwned
           dictionaryOwned := memory.dictionaryOwned, cellsOwned := memory.cellsOwned }
  · intro node
    simpa only [readSubscript, frame.dictionary] using memory.cellRead node
  · intro node
    exact (frame.arrays node).trans (memory.arrays node)

theorem childFrame_afterDictionaryWrite {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {address : Nat} {role : StorageRole}
    {key : Int} {value : Value} (memory : ChildMemory owners heap layout children)
    (owned : owners address = some role) (different : .childDictionary ≠ role)
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    ChildStorageFrame heap after layout := by
  exact ⟨dictionaryWrite_attribute_read heap after _ key value _ "succ" run,
    dictionaryWrite_other_owner_frame owned memory.dictionaryOwned different run,
    fun node => dictionaryWrite_array_frame (memory.arrays node) run⟩

theorem childMemory_afterDictionaryWrite {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {address : Nat} {role : StorageRole}
    {key : Int} {value : Value} (memory : ChildMemory owners heap layout children)
    (owned : owners address = some role) (different : .childDictionary ≠ role)
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    ChildMemory owners after layout children :=
  childMemory_afterFrame memory (childFrame_afterDictionaryWrite memory owned different run)

theorem childMemory_afterForeignArray {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {address : Nat} {role : StorageRole}
    {values next : List Value} (memory : ChildMemory owners heap layout children)
    (owned : owners address = some role) (different : ∀ node, .childList (layout.label node) ≠ role)
    (read : heap address = some (.array values))
    (result : after = replaceObject heap address (.array next)) :
    ChildMemory owners after layout children := by
  have mutation : ArrayMutation heap after := by rw [result]; exact .change read
  obtain ⟨entries, order, dictionary⟩ := memory.dictionaryTyped
  apply childMemory_afterFrame memory
  refine ⟨arrayMutation_attribute_read heap after mutation _ "succ",
    arrayMutation_dictionary heap after mutation _ _ _ dictionary, ?_⟩
  intro node
  rw [result]
  exact replaceObject_other _ _ _ _ (storage_roles_separate owners _ _ _ _
    (memory.cellsOwned node) owned (different node))

theorem childMemory_afterRootAppend {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {address : Nat} {value : Value}
    (memory : ChildMemory owners heap layout children) (owned : owners address = some .rootChildren)
    (run : arrayAppend heap (.reference address) value = some after) :
    ChildMemory owners after layout children := by
  cases read : heap address <;> simp [arrayAppend, read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact childMemory_afterForeignArray memory owned (by intro node impossible; cases impossible) read rfl

theorem childMemory_afterRootRemove {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {address : Nat} {value : Value}
    (memory : ChildMemory owners heap layout children) (owned : owners address = some .rootChildren)
    (run : arrayRemove heap (.reference address) value = some after) :
    ChildMemory owners after layout children := by
  cases read : heap address <;> simp [arrayRemove, read] at run
  rename_i object
  cases object <;> simp at run
  rcases run with ⟨_, rfl⟩
  exact childMemory_afterForeignArray memory owned (by intro node impossible; cases impossible) read rfl

@[expose] def FieldStorageOwner (owners : StorageOwners) (heap : Heap) (tree : Value)
    (name : String) (role : StorageRole) : Prop :=
  ∀ receiver, readAttribute heap tree name = some receiver →
    ∃ address, receiver = .reference address ∧ owners address = some role

theorem fieldStorageOwner_afterReadFrame {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {name : String} {role : StorageRole} (owned : FieldStorageOwner owners heap tree name role)
    (frame : readAttribute after tree name = readAttribute heap tree name) :
    FieldStorageOwner owners after tree name role := by
  intro receiver read
  rw [frame] at read
  exact owned receiver read

theorem childMemory_afterLevels {owners : StorageOwners} {heap after : Heap} {layout : ChildLayout N}
    {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (owned : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (run : TreeLevelWriteRun (.reference layout.tree) heap after) :
    ChildMemory owners after layout children := by
  induction run with
  | done => exact memory
  | @write heap receiver key value middle after fieldRead write rest ih =>
    obtain ⟨address, rfl, role⟩ := owned receiver fieldRead
    have next := childMemory_afterDictionaryWrite memory role (by intro impossible; cases impossible) write
    have nextOwner := fieldStorageOwner_afterReadFrame owned
      (dictionaryWrite_attribute_read heap middle _ key (.integer value) _ "level" write)
    exact ih next nextOwner


def childMemory_treeView {owners : StorageOwners} {heap : Heap} {layout : ChildLayout N}
    {children : N → List Value} (memory : ChildMemory owners heap layout children) :
    TreeChildrenMemory heap (.reference layout.tree) children where
  label := layout.label
  dictionary := .reference layout.dictionary
  cell := layout.cell
  fieldRead := memory.fieldRead
  cellRead := memory.cellRead
  arrays := memory.arrays

def childMemory_treeOwnership {owners : StorageOwners} {heap : Heap} {layout : ChildLayout N}
    {children : N → List Value} (memory : ChildMemory owners heap layout children) :
    TreeChildrenOwnership owners (childMemory_treeView memory) where
  treeAddress := layout.tree
  dictionaryAddress := layout.dictionary
  treeReference := rfl
  dictionaryReference := rfl
  treeOwned := memory.treeOwned
  dictionaryOwned := memory.dictionaryOwned
  cellsOwned := memory.cellsOwned

end LNF.Reducible.DfsD3
