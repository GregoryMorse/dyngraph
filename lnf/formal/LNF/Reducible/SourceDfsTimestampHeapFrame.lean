module

public import LNF.Reducible.SourceDfsStorageOwnership
import LNF.Reducible.SourceDfsTreeWrites

public section

/-! Literal existing-list slot assignment then reverse-dictionary assignment.
    Ownership comes from ordinary fresh source allocations. All represented
    Tree objects, including optional level and child arrays, are framed even
    though interval and child objects have the SAME Python list type. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

universe u
variable {N : Type u}

@[expose] def arraySet (heap : Heap) (receiver : Value) (index : Nat) (value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array entries) =>
      if index < entries.length then
        some (replaceObject heap address (.array (entries.set index value)))
      else none
    | _ => none
  | _ => none

theorem arraySet_mutation {heap after : Heap} {receiver : Value} {index : Nat} {value : Value}
    (run : arraySet heap receiver index value = some after) : ArrayMutation heap after := by
  cases receiver <;> simp [arraySet] at run
  rename_i address
  cases read : heap address <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  rcases run with ⟨_, rfl⟩
  exact .change read

@[expose] def TreeStorageFrame (owners : StorageOwners) (heap after : Heap) : Prop :=
  ∀ address role, owners address = some role → role.isTree = true → after address = heap address

theorem treeStorageFrame_refl (owners : StorageOwners) (heap : Heap) :
    TreeStorageFrame owners heap heap := by
  intro address role owned tree
  rfl

theorem treeStorageFrame_trans {owners : StorageOwners} {heap middle after : Heap}
    (first : TreeStorageFrame owners heap middle) (second : TreeStorageFrame owners middle after) :
    TreeStorageFrame owners heap after := by
  intro address role owned tree
  exact (second address role owned tree).trans (first address role owned tree)

theorem replaceOwned_foreign_frame {owners : StorageOwners} {heap : Heap} {address : Nat}
    {role : StorageRole} (object : Object) (owned : owners address = some role)
    (foreign : role.isTree = false) :
    TreeStorageFrame owners heap (replaceObject heap address object) := by
  intro location oldRole oldOwned oldTree
  apply replaceObject_other
  apply storage_roles_separate owners location address oldRole role oldOwned owned
  intro same
  rw [same, foreign] at oldTree
  cases oldTree

theorem arraySet_foreign_frame {owners : StorageOwners} {heap after : Heap} {address index : Nat}
    {role : StorageRole} {value : Value} (owned : owners address = some role)
    (foreign : role.isTree = false)
    (run : arraySet heap (.reference address) index value = some after) :
    TreeStorageFrame owners heap after := by
  cases read : heap address <;> simp [arraySet, read] at run
  rename_i object
  cases object <;> simp at run
  rcases run with ⟨_, rfl⟩
  exact replaceOwned_foreign_frame _ owned foreign

theorem dictionaryWrite_foreign_frame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {role : StorageRole} {key : Int} {value : Value} (owned : owners address = some role)
    (foreign : role.isTree = false)
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    TreeStorageFrame owners heap after := by
  cases read : heap address <;> simp [dictionaryWrite, read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact replaceOwned_foreign_frame _ owned foreign

structure TimestampStorage (owners : StorageOwners) (heap : Heap)
    (intervals reverse : Value) where
  intervalAddress : Nat
  intervalReference : intervals = .reference intervalAddress
  intervalOwned : owners intervalAddress = some .intervalDictionary
  intervalEntries : Int → Option Value
  intervalOrder : List Int
  intervalHeap : heap intervalAddress = some (.dictionary intervalEntries intervalOrder)
  reverseAddress : Nat
  reverseReference : reverse = .reference reverseAddress
  reverseOwned : owners reverseAddress = some .reverseDictionary
  cellsOwned : ∀ node cell, readSubscript heap intervals (.integer node) = some cell →
    ∃ address, cell = .reference address ∧ owners address = some (.intervalList node)

inductive TimestampHeapRun (intervals reverse : Value) (node : Int) (index : Nat) (time : Int) :
    Heap → Heap → Prop where
  | write {heap middle after : Heap} {cell : Value}
      (lookup : readSubscript heap intervals (.integer node) = some cell)
      (slot : arraySet heap cell index (.integer time) = some middle)
      (reverseWrite : dictionaryWrite middle reverse time (.integer node) = some after) :
      TimestampHeapRun intervals reverse node index time heap after

theorem timestampHeapRun_tree_frame {owners : StorageOwners} {heap after : Heap}
    {intervals reverse : Value} {node time : Int} {index : Nat}
    (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapRun intervals reverse node index time heap after) :
    TreeStorageFrame owners heap after := by
  cases run with
  | write lookup slot reverseWrite =>
    obtain ⟨address, rfl, owned⟩ := storage.cellsOwned node _ lookup
    have first := arraySet_foreign_frame owned (by rfl) slot
    rw [storage.reverseReference] at reverseWrite
    exact treeStorageFrame_trans first
      (dictionaryWrite_foreign_frame storage.reverseOwned (by rfl) reverseWrite)

theorem timestampHeapRun_live {state : OwnedHeap} {after : Heap}
    {intervals reverse : Value} {node time : Int} {index : Nat} (live : StorageLive state)
    (run : TimestampHeapRun intervals reverse node index time state.heap after) :
    StorageLive ⟨after, state.owners⟩ := by
  cases run with
  | @write middle after cell lookup slot reverseWrite =>
    have middleLive : StorageLive ⟨middle, state.owners⟩ :=
      arrayMutation_storageLive live (arraySet_mutation slot)
    exact dictionaryWrite_storageLive (state := ⟨middle, state.owners⟩) middleLive reverseWrite

theorem treeStorageFrame_attribute {owners : StorageOwners} {heap after : Heap} {address : Nat}
    (frame : TreeStorageFrame owners heap after) (owned : owners address = some .treeAttributes)
    (name : String) :
    readAttribute after (.reference address) name = readAttribute heap (.reference address) name := by
  simp only [readAttribute, frame address .treeAttributes owned rfl]

theorem treeStorageFrame_subscript {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {role : StorageRole} (frame : TreeStorageFrame owners heap after)
    (owned : owners address = some role) (tree : role.isTree = true) (key : Value) :
    readSubscript after (.reference address) key = readSubscript heap (.reference address) key := by
  cases key <;> simp only [readSubscript]
  rw [frame address role owned tree]

structure TreeParentOwnership (owners : StorageOwners) (tree dictionary : Value) where
  treeAddress : Nat
  dictionaryAddress : Nat
  treeReference : tree = .reference treeAddress
  dictionaryReference : dictionary = .reference dictionaryAddress
  treeOwned : owners treeAddress = some .treeAttributes
  dictionaryOwned : owners dictionaryAddress = some .parentDictionary

def treeParentMemory_afterFrame {parent : N → Option N} {owners : StorageOwners} {heap after : Heap}
    (memory : TreeParentMemory parent heap)
    (ownership : TreeParentOwnership owners memory.tree memory.dictionary)
    (frame : TreeStorageFrame owners heap after) : TreeParentMemory parent after where
  label := memory.label
  label_injective := memory.label_injective
  tree := memory.tree
  dictionary := memory.dictionary
  attributeRead := by
    rw [ownership.treeReference]
    exact (treeStorageFrame_attribute frame ownership.treeOwned "pred").trans
      (by simpa [ownership.treeReference] using memory.attributeRead)
  reads := by
    intro node
    rw [ownership.dictionaryReference]
    exact (treeStorageFrame_subscript frame ownership.dictionaryOwned rfl _).trans
      (by simpa [ownership.dictionaryReference] using memory.reads node)

/- Every child pointer and its ordered list read are transported through the
   SAME produced timestamp heap, with no supplied correct post-tree. -/
structure TreeChildrenMemory (heap : Heap) (tree : Value) (children : N → List Value) where
  label : N → Int
  dictionary : Value
  cell : N → Nat
  fieldRead : readAttribute heap tree "succ" = some dictionary
  cellRead : ∀ node, readSubscript heap dictionary (.integer (label node)) = some (.reference (cell node))
  arrays : ∀ node, heap (cell node) = some (.array (children node))

structure TreeChildrenOwnership {heap : Heap} {tree : Value} {children : N → List Value}
    (owners : StorageOwners) (memory : TreeChildrenMemory heap tree children) where
  treeAddress : Nat
  dictionaryAddress : Nat
  treeReference : tree = .reference treeAddress
  dictionaryReference : memory.dictionary = .reference dictionaryAddress
  treeOwned : owners treeAddress = some .treeAttributes
  dictionaryOwned : owners dictionaryAddress = some .childDictionary
  cellsOwned : ∀ node, owners (memory.cell node) = some (.childList (memory.label node))

def treeChildrenMemory_afterFrame {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {children : N → List Value} (memory : TreeChildrenMemory heap tree children)
    (ownership : TreeChildrenOwnership owners memory)
    (frame : TreeStorageFrame owners heap after) : TreeChildrenMemory after tree children where
  label := memory.label
  dictionary := memory.dictionary
  cell := memory.cell
  fieldRead := by
    have same := (treeStorageFrame_attribute frame ownership.treeOwned "succ")
    have field : readAttribute after tree "succ" = readAttribute heap tree "succ" :=
      by simpa only [ownership.treeReference] using same
    exact field.trans memory.fieldRead
  cellRead := by
    intro node
    rw [ownership.dictionaryReference]
    exact (treeStorageFrame_subscript frame ownership.dictionaryOwned rfl _).trans
      (by simpa [ownership.dictionaryReference] using memory.cellRead node)
  arrays := by
    intro node
    exact (frame (memory.cell node) _ (ownership.cellsOwned node) rfl).trans (memory.arrays node)


theorem dictionaryWrite_other_owner_frame {owners : StorageOwners} {heap after : Heap}
    {address location : Nat} {role other : StorageRole} {key : Int} {value : Value}
    (owned : owners address = some role) (otherOwned : owners location = some other)
    (different : other ≠ role)
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    after location = heap location := by
  cases read : heap address <;> simp [dictionaryWrite, read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact replaceObject_other _ _ _ _
    (storage_roles_separate owners location address other role otherOwned owned different)

theorem timestampHeapRun_interval_frame {owners : StorageOwners} {heap after : Heap}
    {intervals reverse : Value} {node time : Int} {index : Nat}
    (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapRun intervals reverse node index time heap after) :
    after storage.intervalAddress = heap storage.intervalAddress := by
  cases run with
  | @write middle after cell lookup slot reverseWrite =>
    have middleRead : middle storage.intervalAddress = heap storage.intervalAddress :=
      arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ storage.intervalHeap
    have reverseWrite' := reverseWrite
    rw [storage.reverseReference] at reverseWrite'
    have afterRead : after storage.intervalAddress = middle storage.intervalAddress :=
      dictionaryWrite_other_owner_frame storage.reverseOwned storage.intervalOwned
        (by intro impossible; cases impossible) reverseWrite'
    exact afterRead.trans middleRead

@[expose] def timestampStorage_afterRun {owners : StorageOwners} {heap after : Heap}
    {intervals reverse : Value} {node time : Int} {index : Nat}
    (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapRun intervals reverse node index time heap after) :
    TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (timestampHeapRun_interval_frame storage run).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro key value read
    have lookupFrame : readSubscript after intervals (.integer key) =
        readSubscript heap intervals (.integer key) := by
      have frame := timestampHeapRun_interval_frame storage run
      simp only [storage.intervalReference, readSubscript, frame]
    rw [lookupFrame] at read
    exact storage.cellsOwned key value read

inductive TimestampHeapSequence (intervals reverse : Value) : Heap → Heap → Prop where
  | done (heap : Heap) : TimestampHeapSequence intervals reverse heap heap
  | step {heap middle after : Heap} {node time : Int} {index : Nat}
      (head : TimestampHeapRun intervals reverse node index time heap middle)
      (tail : TimestampHeapSequence intervals reverse middle after) :
      TimestampHeapSequence intervals reverse heap after

theorem timestampHeapSequence_frame {owners : StorageOwners} {heap after : Heap}
    {intervals reverse : Value} (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapSequence intervals reverse heap after) :
    TreeStorageFrame owners heap after := by
  induction run with
  | done => exact treeStorageFrame_refl _ _
  | step head tail ih =>
    exact treeStorageFrame_trans (timestampHeapRun_tree_frame storage head)
      (ih (timestampStorage_afterRun storage head))

def treeChildrenMemory_afterTimestamps {owners : StorageOwners} {heap after : Heap} {tree : Value}
    {children : N → List Value} {intervals reverse : Value}
    (memory : TreeChildrenMemory heap tree children)
    (ownership : TreeChildrenOwnership owners memory)
    (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapSequence intervals reverse heap after) : TreeChildrenMemory after tree children :=
  treeChildrenMemory_afterFrame memory ownership (timestampHeapSequence_frame storage run)

def treeParentMemory_afterTimestamps {parent : N → Option N} {owners : StorageOwners} {heap after : Heap}
    {intervals reverse : Value} (memory : TreeParentMemory parent heap)
    (ownership : TreeParentOwnership owners memory.tree memory.dictionary)
    (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapSequence intervals reverse heap after) : TreeParentMemory parent after :=
  treeParentMemory_afterFrame memory ownership (timestampHeapSequence_frame storage run)

end LNF.Reducible.DfsD3
