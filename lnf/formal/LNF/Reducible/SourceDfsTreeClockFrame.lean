module

public import LNF.Reducible.SourceDfsReparentConsistency

public section

/-! Actual Tree operations frame clock storage on the SAME shared heap.
    Compose that result with literal timestamps to carry constructed child
    reads and logical consistency after initial source reparenting. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def ClockStorageFrame (owners : StorageOwners) (heap after : Heap) : Prop :=
  ∀ address role, owners address = some role → role.isTree = false → after address = heap address

theorem clockStorageFrame_refl (owners : StorageOwners) (heap : Heap) :
    ClockStorageFrame owners heap heap := by intro address role owned clock; rfl

theorem clockStorageFrame_trans {owners : StorageOwners} {heap middle after : Heap}
    (first : ClockStorageFrame owners heap middle) (last : ClockStorageFrame owners middle after) :
    ClockStorageFrame owners heap after := by
  intro address role owned clock
  exact (last address role owned clock).trans (first address role owned clock)

theorem replaceOwned_tree_clockFrame {owners : StorageOwners} {heap : Heap} {address : Nat}
    {role : StorageRole} (object : Object) (owned : owners address = some role)
    (tree : role.isTree = true) : ClockStorageFrame owners heap (replaceObject heap address object) := by
  intro location oldRole oldOwned clock
  apply replaceObject_other
  apply storage_roles_separate owners location address oldRole role oldOwned owned
  intro same
  rw [same, tree] at clock
  cases clock

theorem arrayAppend_tree_clockFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {role : StorageRole} {value : Value} (owned : owners address = some role) (tree : role.isTree = true)
    (run : arrayAppend heap (.reference address) value = some after) : ClockStorageFrame owners heap after := by
  cases read : heap address <;> simp [arrayAppend, read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact replaceOwned_tree_clockFrame _ owned tree

theorem arrayRemove_tree_clockFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {role : StorageRole} {value : Value} (owned : owners address = some role) (tree : role.isTree = true)
    (run : arrayRemove heap (.reference address) value = some after) : ClockStorageFrame owners heap after := by
  cases read : heap address <;> simp [arrayRemove, read] at run
  rename_i object
  cases object <;> simp at run
  rcases run with ⟨_, rfl⟩
  exact replaceOwned_tree_clockFrame _ owned tree

theorem dictionaryWrite_tree_clockFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {role : StorageRole} {key : Int} {value : Value} (owned : owners address = some role) (tree : role.isTree = true)
    (run : dictionaryWrite heap (.reference address) key value = some after) : ClockStorageFrame owners heap after := by
  cases read : heap address <;> simp [dictionaryWrite, read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact replaceOwned_tree_clockFrame _ owned tree

@[expose] def timestampStorage_afterTreeFrame {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value}
    (storage : TimestampStorage owners heap intervals reverse) (frame : ClockStorageFrame owners heap after) :
    TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (frame storage.intervalAddress .intervalDictionary storage.intervalOwned rfl).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro node cell read
    have lookupFrame : readSubscript after intervals (.integer node) = readSubscript heap intervals (.integer node) := by
      have same := frame storage.intervalAddress .intervalDictionary storage.intervalOwned rfl
      simp only [storage.intervalReference, readSubscript, same]
    rw [lookupFrame] at read
    exact storage.cellsOwned node cell read

theorem treeRemoveCore_clockFrame {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (run : TreeRemoveCoreRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) : ClockStorageFrame owners heap after := by
  cases run with
  | virtualSkip => exact clockStorageFrame_refl _ _
  | virtualErase header virtual rootRead present erase =>
    obtain ⟨address, equal, owned⟩ := rootOwner _ rootRead
    rw [equal] at erase
    exact arrayRemove_tree_clockFrame owned rfl erase
  | @real rootChildren dictionary h1 h2 after header nonVirtual rootRead append erase parentRead assign =>
    have dictionaryEqual : header.successorDictionary = .reference layout.dictionary :=
      Option.some.inj (header.successorRead.symm.trans memory.fieldRead)
    have rootEqual : rootChildren = .reference (layout.cell root) := by
      rw [dictionaryEqual] at rootRead
      exact Option.some.inj (rootRead.symm.trans (memory.cellRead root))
    have sourceEqual : header.children = .reference (layout.cell source) := by
      have read := header.childrenRead
      rw [dictionaryEqual] at read
      exact Option.some.inj (read.symm.trans (memory.cellRead source))
    rw [rootEqual] at append
    rw [sourceEqual] at erase
    have first := arrayAppend_tree_clockFrame (memory.cellsOwned root) rfl append
    have second := arrayRemove_tree_clockFrame (memory.cellsOwned source) rfl erase
    have parentFrame : readAttribute h2 (.reference layout.tree) "pred" =
        readAttribute heap (.reference layout.tree) "pred" :=
      (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) _ "pred").trans
        (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) _ "pred")
    obtain ⟨address, equal, owned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    exact clockStorageFrame_trans (clockStorageFrame_trans first second)
      (dictionaryWrite_tree_clockFrame owned rfl assign)

theorem treeAddCore_clockFrame [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (run : TreeAddCoreRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) : ClockStorageFrame owners heap after := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    obtain ⟨address, equal, owned⟩ := rootOwner _ rootRead
    rw [equal] at append
    exact arrayAppend_tree_clockFrame owned rfl append
  | @real successorDictionary rootChildren sourceChildren dictionary h1 h2 after header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have dictionaryEqual : successorDictionary = .reference layout.dictionary :=
      Option.some.inj (successorRead.symm.trans memory.fieldRead)
    have rootEqual : rootChildren = .reference (layout.cell root) := by
      rw [dictionaryEqual] at rootRead
      exact Option.some.inj (rootRead.symm.trans (memory.cellRead root))
    rw [rootEqual] at erase
    have m1 := childMemory_afterRemove memory root (.integer (layout.label target)) erase
    have sourceEqual : sourceChildren = .reference (layout.cell source) := by
      rw [dictionaryEqual] at childrenRead
      exact Option.some.inj (childrenRead.symm.trans (m1.cellRead source))
    rw [sourceEqual] at append
    have first := arrayRemove_tree_clockFrame (memory.cellsOwned root) rfl erase
    have second := arrayAppend_tree_clockFrame (memory.cellsOwned source) rfl append
    have parentFrame : readAttribute h2 (.reference layout.tree) "pred" =
        readAttribute heap (.reference layout.tree) "pred" :=
      (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) _ "pred").trans
        (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) _ "pred")
    obtain ⟨address, equal, owned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    exact clockStorageFrame_trans (clockStorageFrame_trans first second)
      (dictionaryWrite_tree_clockFrame owned rfl assign)

theorem treeLevelWrite_clockFrame {owners : StorageOwners} {heap after : Heap} {tree : Value}
    (levelOwner : FieldStorageOwner owners heap tree "level" .levelDictionary)
    (run : TreeLevelWriteRun tree heap after) : ClockStorageFrame owners heap after := by
  induction run with
  | done => exact clockStorageFrame_refl _ _
  | @write heap receiver key value middle after fieldRead write rest ih =>
    obtain ⟨address, equal, owned⟩ := levelOwner _ fieldRead
    rw [equal] at write
    have first := dictionaryWrite_tree_clockFrame owned rfl write
    have nextOwner := fieldStorageOwner_afterReadFrame levelOwner
      (dictionaryWrite_attribute_read _ _ _ _ _ tree "level" (by simpa [equal] using write))
    exact clockStorageFrame_trans first (ih nextOwner)

theorem treeRemoveWrite_clockFrame {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (run : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) : ClockStorageFrame owners heap after := by
  cases run with
  | run core depth =>
    exact clockStorageFrame_trans (treeRemoveCore_clockFrame memory root source target rootOwner parentOwner core)
      (treeLevelWrite_clockFrame (fieldStorageOwner_afterReadFrame levelOwner
        (treeRemoveCore_attribute_frame "level" core)) depth)

theorem treeAddWrite_clockFrame [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (run : TreeAddWriteRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) : ClockStorageFrame owners heap after := by
  cases run with
  | run core depth =>
    exact clockStorageFrame_trans (treeAddCore_clockFrame memory root source target rootOwner parentOwner core)
      (treeLevelWrite_clockFrame (fieldStorageOwner_afterReadFrame levelOwner
        (treeAddCore_attribute_frame "level" core)) depth)

theorem initialReparent_clockFrame [DecidableEq N] {owners : StorageOwners} {heap detached after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root oldParent source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (remove : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label oldParent) (layout.label target)
      (layout.label root) detached)
    (add : TreeAddWriteRun detached (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) : ClockStorageFrame owners heap after := by
  have first := treeRemoveWrite_clockFrame memory root oldParent target rootOwner parentOwner levelOwner remove
  have middle := treeRemoveWrite_childMemory memory root oldParent target rootOwner parentOwner levelOwner remove
  have second := treeAddWrite_clockFrame middle root source target
    (fieldStorageOwner_afterReadFrame rootOwner (treeRemoveWrite_attribute_frame "root_succ" remove))
    (fieldStorageOwner_afterReadFrame parentOwner (treeRemoveWrite_attribute_frame "pred" remove))
    (fieldStorageOwner_afterReadFrame levelOwner (treeRemoveWrite_attribute_frame "level" remove)) add
  exact clockStorageFrame_trans first second

theorem childMemory_afterTimestamps {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} {intervals reverse : Value}
    (memory : ChildMemory owners heap layout children)
    (storage : TimestampStorage owners heap intervals reverse)
    (run : TimestampHeapSequence intervals reverse heap after) : ChildMemory owners after layout children := by
  have frame := timestampHeapSequence_frame storage run
  apply childMemory_afterFrame memory
  exact ⟨treeStorageFrame_attribute frame memory.treeOwned "succ",
    frame layout.dictionary .childDictionary memory.dictionaryOwned rfl,
    fun node => frame (layout.cell node) _ (memory.cellsOwned node) rfl⟩

theorem reparentTimestamps_childMemory [DecidableEq N] {owners : StorageOwners}
    {heap detached attached after : Heap} {layout : ChildLayout N} {parent : N → Option N}
    {children : N → List Value} {intervals reverse : Value}
    (memory : ChildMemory owners heap layout children)
    (storage : TimestampStorage owners heap intervals reverse)
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root oldParent source target : N) (parentRead : parent target = some oldParent)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (remove : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label oldParent) (layout.label target)
      (layout.label root) detached)
    (add : TreeAddWriteRun detached (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) attached)
    (timestamps : TimestampHeapSequence intervals reverse attached after) :
    ChildMemory owners after layout (initialReparentChildren layout children root oldParent source target) ∧
    EncodedChildConsistency layout (changedParent parent target source)
      (initialReparentChildren layout children root oldParent source target) ∧
    UniqueChildLists (initialReparentChildren layout children root oldParent source target) := by
  obtain ⟨attachedMemory, afterConsistent, afterUnique⟩ := initialReparent_heap_childConsistency
    memory consistent unique root oldParent source target parentRead rootOwner parentOwner levelOwner remove add
  let attachedClock := timestampStorage_afterTreeFrame storage
    (initialReparent_clockFrame memory root oldParent source target rootOwner parentOwner levelOwner remove add)
  exact ⟨childMemory_afterTimestamps attachedMemory attachedClock timestamps, afterConsistent, afterUnique⟩

end LNF.Reducible.DfsD3
