module

public import LNF.Reducible.SourceDfsChildMemory
public import LNF.Reducible.SourceDfsTreeWrites

public section

/-! Derive ordered child effects from actual guarded Tree calls, including
    root_succ branches and optional level writes. Current pointers are ordinary
    input; no after-child view or desired after-tree appears in the rules. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def removeCoreChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List Value)
    (root source target : N) : N → List Value :=
  if source = root then children else
    let attachedRoot := changedChildren children root (children root ++ [.integer (layout.label target)])
    changedChildren attachedRoot source ((attachedRoot source).erase (.integer (layout.label target)))

@[expose] def addCoreChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List Value)
    (root source target : N) : N → List Value :=
  if source = root then children else
    let detachedRoot := changedChildren children root ((children root).erase (.integer (layout.label target)))
    changedChildren detachedRoot source (detachedRoot source ++ [.integer (layout.label target)])

theorem treeRemoveCore_attribute_frame {heap after : Heap} {tree : Value} {x y root : Int}
    (name : String) (run : TreeRemoveCoreRun heap tree x y root after) :
    readAttribute after tree name = readAttribute heap tree name := by
  cases run with
  | virtualSkip => rfl
  | virtualErase header virtual rootRead present erase =>
    exact arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) tree name
  | @real rootChildren dictionary h1 h2 after header nonVirtual rootRead append erase parentRead assign =>
    exact (dictionaryWrite_attribute_read _ _ _ _ _ tree name assign).trans
      ((arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) tree name).trans
        (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) tree name))

theorem treeAddCore_attribute_frame {heap after : Heap} {tree : Value} {x y root : Int}
    (name : String) (run : TreeAddCoreRun heap tree x y root after) :
    readAttribute after tree name = readAttribute heap tree name := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    exact arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) tree name
  | @real successorDictionary rootChildren children dictionary h1 h2 after header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    exact (dictionaryWrite_attribute_read _ _ _ _ _ tree name assign).trans
      ((arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) tree name).trans
        (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) tree name))

theorem treeLevelWriteRun_attribute_frame {heap after : Heap} {tree : Value}
    (name : String) (run : TreeLevelWriteRun tree heap after) :
    readAttribute after tree name = readAttribute heap tree name := by
  induction run with
  | done => rfl
  | write fieldRead write rest ih => exact ih.trans (dictionaryWrite_attribute_read _ _ _ _ _ tree name write)

theorem treeRemoveWrite_attribute_frame {heap after : Heap} {tree : Value} {x y root : Int}
    (name : String) (run : TreeRemoveWriteRun heap tree x y root after) :
    readAttribute after tree name = readAttribute heap tree name := by
  cases run with
  | run core depth => exact (treeLevelWriteRun_attribute_frame name depth).trans (treeRemoveCore_attribute_frame name core)

theorem treeAddWrite_attribute_frame {heap after : Heap} {tree : Value} {x y root : Int}
    (name : String) (run : TreeAddWriteRun heap tree x y root after) :
    readAttribute after tree name = readAttribute heap tree name := by
  cases run with
  | run core depth => exact (treeLevelWriteRun_attribute_frame name depth).trans (treeAddCore_attribute_frame name core)

theorem treeRemoveCore_childMemory [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (run : TreeRemoveCoreRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) :
    ChildMemory owners after layout (removeCoreChildren layout children root source target) := by
  cases run with
  | virtualSkip header virtual rootRead absent =>
    have same := layout.label_injective virtual
    simpa [removeCoreChildren, same] using memory
  | virtualErase header virtual rootRead present erase =>
    obtain ⟨address, equal, owned⟩ := rootOwner _ rootRead
    rw [equal] at erase
    have same := layout.label_injective virtual
    simpa [removeCoreChildren, same] using childMemory_afterRootRemove memory owned erase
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
    have m1 := childMemory_afterAppend memory root (.integer (layout.label target)) append
    have m2 := childMemory_afterRemove m1 source (.integer (layout.label target)) erase
    have parentFrame : readAttribute h2 (.reference layout.tree) "pred" =
        readAttribute heap (.reference layout.tree) "pred" :=
      (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) _ "pred").trans
        (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) _ "pred")
    obtain ⟨address, equal, owned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    have m3 := childMemory_afterDictionaryWrite m2 owned (by intro impossible; cases impossible) assign
    have different : source ≠ root := by intro same; exact nonVirtual (congrArg layout.label same)
    simpa [removeCoreChildren, different] using m3

theorem treeAddCore_childMemory [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (run : TreeAddCoreRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) :
    ChildMemory owners after layout (addCoreChildren layout children root source target) := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    obtain ⟨address, equal, owned⟩ := rootOwner _ rootRead
    rw [equal] at append
    have same := layout.label_injective virtual
    simpa [addCoreChildren, same] using childMemory_afterRootAppend memory owned append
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
    have m2 := childMemory_afterAppend m1 source (.integer (layout.label target)) append
    have parentFrame : readAttribute h2 (.reference layout.tree) "pred" =
        readAttribute heap (.reference layout.tree) "pred" :=
      (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) _ "pred").trans
        (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) _ "pred")
    obtain ⟨address, equal, owned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    have m3 := childMemory_afterDictionaryWrite m2 owned (by intro impossible; cases impossible) assign
    have different : source ≠ root := by intro same; exact nonVirtual (congrArg layout.label same)
    simpa [addCoreChildren, different] using m3

theorem treeRemoveWrite_childMemory [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (run : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) :
    ChildMemory owners after layout (removeCoreChildren layout children root source target) := by
  cases run with
  | run core depth =>
    have view := treeRemoveCore_childMemory memory root source target rootOwner parentOwner core
    exact childMemory_afterLevels view
      (fieldStorageOwner_afterReadFrame levelOwner (treeRemoveCore_attribute_frame "level" core)) depth

theorem treeAddWrite_childMemory [DecidableEq N] {owners : StorageOwners} {heap after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (run : TreeAddWriteRun heap (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) :
    ChildMemory owners after layout (addCoreChildren layout children root source target) := by
  cases run with
  | run core depth =>
    have view := treeAddCore_childMemory memory root source target rootOwner parentOwner core
    exact childMemory_afterLevels view
      (fieldStorageOwner_afterReadFrame levelOwner (treeAddCore_attribute_frame "level" core)) depth

@[expose] def initialReparentChildren [DecidableEq N] (layout : ChildLayout N) (children : N → List Value)
    (root oldParent source target : N) : N → List Value :=
  addCoreChildren layout (removeCoreChildren layout children root oldParent target) root source target

theorem initialReparent_childMemory [DecidableEq N] {owners : StorageOwners} {heap detached after : Heap}
    {layout : ChildLayout N} {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (root oldParent source target : N)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (remove : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label oldParent) (layout.label target)
      (layout.label root) detached)
    (add : TreeAddWriteRun detached (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) :
    ChildMemory owners after layout (initialReparentChildren layout children root oldParent source target) := by
  have middle := treeRemoveWrite_childMemory memory root oldParent target rootOwner parentOwner levelOwner remove
  exact treeAddWrite_childMemory middle root source target
    (fieldStorageOwner_afterReadFrame rootOwner (treeRemoveWrite_attribute_frame "root_succ" remove))
    (fieldStorageOwner_afterReadFrame parentOwner (treeRemoveWrite_attribute_frame "pred" remove))
    (fieldStorageOwner_afterReadFrame levelOwner (treeRemoveWrite_attribute_frame "level" remove)) add

end LNF.Reducible.DfsD3
