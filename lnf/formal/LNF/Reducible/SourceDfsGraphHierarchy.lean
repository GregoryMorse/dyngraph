module

public import LNF.Reducible.SourceDfsGraphControl

public section

/-! Dynamic child/parent hierarchy after actual Tree remove/reparent writes.
    All current representations are before-state inputs. New parent/child
    functions and memories are constructed from the SAME normal operations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure GraphHierarchy (state : OwnedHeap) (layout : ChildLayout N) (parentAddress : Nat)
    (root : N) (tree : HybridTree N) : Prop where
  hierarchy : HierarchyMemory state layout parentAddress tree
  parentTyped : ∃ entries order, state.heap parentAddress = some (.dictionary entries order)
  consistent : EncodedChildConsistency layout tree.parent (encodedChildren layout tree.children)
  unique : UniqueChildLists (encodedChildren layout tree.children)
  rootNil : tree.parent root = none
  levelTyped : LevelDictionaryTyped state.heap (.reference layout.tree)
  rootOwner : FieldStorageOwner state.owners state.heap (.reference layout.tree) "root_succ" .rootChildren
  levelOwner : FieldStorageOwner state.owners state.heap (.reference layout.tree) "level" .levelDictionary

theorem graphHierarchy_parentOwner {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root : N} {tree : HybridTree N} (before : GraphHierarchy state layout parentAddress root tree) :
    FieldStorageOwner state.owners state.heap (.reference layout.tree) "pred" .parentDictionary := by
  intro receiver read
  have equal : receiver = .reference parentAddress := Option.some.inj (read.symm.trans before.hierarchy.parentField)
  exact ⟨parentAddress, equal, before.hierarchy.parentOwner⟩

theorem graphHierarchy_parentView {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root : N} {tree : HybridTree N} (before : GraphHierarchy state layout parentAddress root tree) :
    ∃ view : ParentDictionaryView state.heap (.reference layout.tree), view.address = parentAddress := by
  obtain ⟨entries, order, read⟩ := before.parentTyped
  exact ⟨⟨parentAddress, entries, order, read, before.hierarchy.parentField⟩, rfl⟩

theorem graphHierarchy_parentEntries {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root : N} {tree : HybridTree N} (before : GraphHierarchy state layout parentAddress root tree)
    (view : ParentDictionaryView state.heap (.reference layout.tree)) (address : view.address = parentAddress)
    (node : N) : view.entries (layout.label node) = some (sourceNodeValue layout.label (tree.parent node)) := by
  have read := before.hierarchy.parentReads node
  rw [← address, parentDictionary_lookup view] at read
  exact read

theorem graphRemove_parentRead {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root : N} {tree : HybridTree N} (before : GraphHierarchy state layout parentAddress root tree)
    (source target : N) (after : Heap)
    (run : TreeRemoveWriteRun state.heap (.reference layout.tree) (layout.label source)
      (layout.label target) (layout.label root) after) : tree.parent target = some source := by
  cases run with
  | run core depth =>
    have headerExists : Nonempty (TreeRemoveHeader state.heap (.reference layout.tree) (layout.label source)
        (layout.label target) (layout.label root)) := by
      cases core with
      | virtualSkip header => exact ⟨header⟩
      | virtualErase header => exact ⟨header⟩
      | real header => exact ⟨header⟩
    obtain ⟨header⟩ := headerExists
    have dictionaryEqual : header.successorDictionary = .reference layout.dictionary :=
      Option.some.inj (header.successorRead.symm.trans before.hierarchy.children.fieldRead)
    have cellRead := header.childrenRead
    rw [dictionaryEqual] at cellRead
    have cellEqual : header.children = .reference (layout.cell source) :=
      Option.some.inj (cellRead.symm.trans (before.hierarchy.children.cellRead source))
    have member := header.member
    rw [cellEqual] at member
    have contains : .integer (layout.label target) ∈ encodedChildren layout tree.children source := by
      simpa [arrayContains, before.hierarchy.children.arrays source] using member
    exact before.consistent source target contains

@[expose] def removedHierarchy [DecidableEq N] (tree : HybridTree N) (root source target : N) : HybridTree N :=
  ⟨changedParent tree.parent target root, removeNodeChildren tree.children root source target⟩

@[expose] def reparentedHierarchy [DecidableEq N] (tree : HybridTree N) (root oldParent source target : N) : HybridTree N :=
  ⟨changedParent tree.parent target source, initialNodeChildren tree.children root oldParent source target⟩

theorem parentOverwrite_reads [DecidableEq N] {heap after : Heap} {layout : ChildLayout N}
    {parentAddress : Nat} {parent : N → Option N}
    (before : ParentDictionaryView heap (.reference layout.tree)) (afterView : ParentDictionaryView after (.reference layout.tree))
    (beforeAddress : before.address = parentAddress) (afterAddress : afterView.address = parentAddress)
    (reads : ∀ node, before.entries (layout.label node) = some (sourceNodeValue layout.label (parent node)))
    (target source : N)
    (effect : ∀ key, afterView.entries key = if key = layout.label target then some (.integer (layout.label source)) else before.entries key) :
    ∀ node, readSubscript after (.reference parentAddress) (.integer (layout.label node)) =
      some (sourceNodeValue layout.label (changedParent parent target source node)) := by
  intro node
  rw [← afterAddress, parentDictionary_lookup afterView, effect]
  by_cases same : node = target
  · simp [same, changedParent, sourceNodeValue]
  · have different : layout.label node ≠ layout.label target := fun equal => same (layout.label_injective equal)
    simpa [different, changedParent, same] using reads node

theorem graphHierarchy_afterRemove [DecidableEq N] {state : OwnedHeap} {layout : ChildLayout N}
    {parentAddress : Nat} {root : N} {tree : HybridTree N}
    (before : GraphHierarchy state layout parentAddress root tree) (source target : N) (after : Heap)
    (run : TreeRemoveWriteRun state.heap (.reference layout.tree) (layout.label source)
      (layout.label target) (layout.label root) after) :
    GraphHierarchy ⟨after, state.owners⟩ layout parentAddress root (removedHierarchy tree root source target) := by
  have parentRead := graphRemove_parentRead before source target after run
  have realTarget : target ≠ root := by
    intro same
    rw [same, before.rootNil] at parentRead
    cases parentRead
  have realLabel : layout.label target ≠ layout.label root := fun equal => realTarget (layout.label_injective equal)
  obtain ⟨oldView, oldAddress⟩ := graphHierarchy_parentView before
  have reads := graphHierarchy_parentEntries before oldView oldAddress
  have anchor : oldView.entries (layout.label root) = some .none := by simpa [before.rootNil, sourceNodeValue] using reads root
  obtain ⟨⟨next, address, effect⟩, typed⟩ := treeRemoveWriteRun_parent (layout.label source) (layout.label target)
    (layout.label root) oldView realLabel anchor before.levelTyped run
  have afterAddress := address.trans oldAddress
  have overwrite : ∀ key, next.entries key =
      if key = layout.label target then some (.integer (layout.label root)) else oldView.entries key := by
    intro key
    rw [effect]
    by_cases virtual : source = root
    · by_cases selected : key = layout.label target
      · subst key
        simpa [virtual, parentRead, sourceNodeValue] using reads target
      · simp [virtual, selected]
    · have different : layout.label source ≠ layout.label root := fun equal => virtual (layout.label_injective equal)
      simp [different]
  have childView := treeRemoveWrite_childMemory before.hierarchy.children root source target before.rootOwner
    (graphHierarchy_parentOwner before) before.levelOwner run
  rw [encoded_removeNodeChildren] at childView
  have consistent := removeCoreChildren_consistent before.consistent before.unique root source target parentRead
  have unique := removeCoreChildren_unique before.consistent before.unique root source target parentRead
  rw [encoded_removeNodeChildren] at consistent unique
  refine { hierarchy := ⟨childView, ?_, parentOverwrite_reads oldView next oldAddress afterAddress reads target root overwrite,
                         before.hierarchy.parentOwner⟩
           parentTyped := ⟨next.entries, next.order, by simpa [afterAddress] using next.dictionary⟩
           consistent := consistent, unique := unique, rootNil := ?_, levelTyped := typed
           rootOwner := fieldStorageOwner_afterReadFrame before.rootOwner (treeRemoveWrite_attribute_frame "root_succ" run)
           levelOwner := fieldStorageOwner_afterReadFrame before.levelOwner (treeRemoveWrite_attribute_frame "level" run) }
  · simpa [afterAddress] using next.fieldRead
  · simp [removedHierarchy, changedParent, Ne.symm realTarget, before.rootNil]

inductive HeapReparentRun (heap : Heap) (layout : ChildLayout N) (parentAddress : Nat)
    (root source target : N) : Heap → Prop where
  | reparent {oldParent : N} {middle after : Heap}
      (read : readSubscript heap (.reference parentAddress) (.integer (layout.label target)) =
        some (.integer (layout.label oldParent)))
      (remove : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label oldParent)
        (layout.label target) (layout.label root) middle)
      (add : TreeAddWriteRun middle (.reference layout.tree) (layout.label source)
        (layout.label target) (layout.label root) after) : HeapReparentRun heap layout parentAddress root source target after

theorem graphReparent_parentRead {state : OwnedHeap} {layout : ChildLayout N} {parentAddress : Nat}
    {root : N} {tree : HybridTree N} (before : GraphHierarchy state layout parentAddress root tree)
    (target oldParent : N)
    (read : readSubscript state.heap (.reference parentAddress) (.integer (layout.label target)) =
      some (.integer (layout.label oldParent))) : tree.parent target = some oldParent := by
  have equal : sourceNodeValue layout.label (tree.parent target) = sourceNodeValue layout.label (some oldParent) :=
    Option.some.inj ((before.hierarchy.parentReads target).symm.trans read)
  exact sourceNodeValue_injective layout.label layout.label_injective equal

theorem graphHierarchy_afterReparent [DecidableEq N] {state : OwnedHeap} {layout : ChildLayout N}
    {parentAddress : Nat} {root : N} {tree : HybridTree N}
    (before : GraphHierarchy state layout parentAddress root tree) (oldParent source target : N)
    (parentRead : tree.parent target = some oldParent) (middle after : Heap)
    (remove : TreeRemoveWriteRun state.heap (.reference layout.tree) (layout.label oldParent)
      (layout.label target) (layout.label root) middle)
    (add : TreeAddWriteRun middle (.reference layout.tree) (layout.label source)
      (layout.label target) (layout.label root) after) :
    GraphHierarchy ⟨after, state.owners⟩ layout parentAddress root (reparentedHierarchy tree root oldParent source target) := by
  have detached := graphHierarchy_afterRemove before oldParent target middle remove
  have realTarget : target ≠ root := by intro same; rw [same, before.rootNil] at parentRead; cases parentRead
  have realLabel : layout.label target ≠ layout.label root := fun equal => realTarget (layout.label_injective equal)
  obtain ⟨oldView, oldAddress⟩ := graphHierarchy_parentView before
  have reads := graphHierarchy_parentEntries before oldView oldAddress
  have anchor : oldView.entries (layout.label root) = some .none := by simpa [before.rootNil, sourceNodeValue] using reads root
  obtain ⟨next, address, effect⟩ := treeInitialReparentWrite_parent (layout.label oldParent) (layout.label source)
    (layout.label target) (layout.label root) oldView realLabel anchor before.levelTyped remove add
  have afterAddress := address.trans oldAddress
  obtain ⟨childView, consistent, unique⟩ := initialReparent_heap_childConsistency before.hierarchy.children before.consistent
    before.unique root oldParent source target parentRead before.rootOwner (graphHierarchy_parentOwner before) before.levelOwner remove add
  rw [encoded_initialNodeChildren] at childView consistent unique
  have afterTyped : LevelDictionaryTyped after (.reference layout.tree) := by
    cases add with
    | run core depth =>
      obtain ⟨detachedView, detachedAddress⟩ := graphHierarchy_parentView detached
      have detachedReads := graphHierarchy_parentEntries detached detachedView detachedAddress
      have detachedAnchor : detachedView.entries (layout.label root) = some .none :=
        by simpa [detached.rootNil, sourceNodeValue] using detachedReads root
      exact treeLevelWriteRun_typed
        (treeAddCore_levelTyped (layout.label source) (layout.label target) (layout.label root)
          detachedView detachedAnchor detached.levelTyped core) depth
  refine { hierarchy := ⟨childView, ?_, parentOverwrite_reads oldView next oldAddress afterAddress reads target source effect,
                         before.hierarchy.parentOwner⟩
           parentTyped := ⟨next.entries, next.order, by simpa [afterAddress] using next.dictionary⟩
           consistent := consistent, unique := unique, rootNil := ?_, levelTyped := afterTyped
           rootOwner := fieldStorageOwner_afterReadFrame before.rootOwner
             ((treeAddWrite_attribute_frame "root_succ" add).trans (treeRemoveWrite_attribute_frame "root_succ" remove))
           levelOwner := fieldStorageOwner_afterReadFrame before.levelOwner
             ((treeAddWrite_attribute_frame "level" add).trans (treeRemoveWrite_attribute_frame "level" remove)) }
  · simpa [afterAddress] using next.fieldRead
  · simp [reparentedHierarchy, changedParent, Ne.symm realTarget, before.rootNil]

end LNF.Reducible.DfsD3
