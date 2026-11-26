module

public import LNF.Reducible.SourceDfsTreeWrites

public section

/-! Derive the attached parent heap from the SAME source remove/add write
    footprints, including optional integer depth writes. The resulting parent
    representation is constructed, never an after-state premise. No validity
    of the final jungle, complete hybrid run or stack path is assumed here. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

theorem treeInitialReparentWrite_parent {heap detached after : Heap} {tree : Value}
    (oldParent x y root : Int) (view : ParentDictionaryView heap tree)
    (realTarget : y ≠ root) (anchor : view.entries root = some .none)
    (typed : LevelDictionaryTyped heap tree)
    (remove : TreeRemoveWriteRun heap tree oldParent y root detached)
    (add : TreeAddWriteRun detached tree x y root after) :
    ∃ next : ParentDictionaryView after tree, next.address = view.address ∧
      ∀ key, next.entries key = if key = y then some (.integer x) else view.entries key := by
  obtain ⟨⟨middle, address1, values1⟩, detachedTyped⟩ :=
    treeRemoveWriteRun_parent oldParent y root view realTarget anchor typed remove
  have middleAnchor : middle.entries root = some .none := by
    rw [values1 root]
    simp [Ne.symm realTarget, anchor]
  obtain ⟨next, address2, values2⟩ :=
    treeAddWriteRun_parent x y root middle realTarget middleAnchor detachedTyped add
  refine ⟨next, address2.trans address1, ?_⟩
  intro key
  rw [values2 key]
  by_cases target : key = y
  · simp [target]
  · simp [target, values1 key]

universe u
variable {V : Type u}

def jungleParentDictionaryView {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap) :
    ParentDictionaryView heap (.reference memory.treeAddress) where
  address := memory.parentAddress
  entries := memory.parents
  order := memory.parentOrder
  dictionary := memory.parent_heap
  fieldRead := by simp [readAttribute, memory.tree_heap, memory.tree_parent]

theorem initialAttached_parentMemory [DecidableEq V] {J : Jungle V}
    {heap detached after : Heap} (memory : JungleMemory J heap) (x y : V)
    (rootNil : memory.parents (memory.label none) = some .none)
    (typed : LevelDictionaryTyped heap (.reference memory.treeAddress))
    (remove : TreeRemoveWriteRun heap (.reference memory.treeAddress)
      (memory.label (J.parent y)) (memory.label (some y)) (memory.label none) detached)
    (add : TreeAddWriteRun detached (.reference memory.treeAddress)
      (memory.label (some x)) (memory.label (some y)) (memory.label none) after) :
    ∃ next : TreeParentMemory (attachedSourceParent J x y) after,
      next.label = memory.label ∧ next.tree = .reference memory.treeAddress ∧
      next.dictionary = .reference memory.parentAddress := by
  have realTarget : memory.label (some y) ≠ memory.label none := by
    intro same
    have impossible := memory.label_injective same
    cases impossible
  let view := jungleParentDictionaryView memory
  obtain ⟨produced, addressEqual, values⟩ := treeInitialReparentWrite_parent
    (memory.label (J.parent y)) (memory.label (some x)) (memory.label (some y)) (memory.label none)
    view realTarget rootNil typed remove add
  let result : TreeParentMemory (attachedSourceParent J x y) after :=
    { label := memory.label
      label_injective := memory.label_injective
      tree := .reference memory.treeAddress
      dictionary := .reference produced.address
      attributeRead := produced.fieldRead
      reads := by
        intro node
        rw [parentDictionary_lookup produced (memory.label node), values (memory.label node)]
        cases node with
        | none =>
          simp [Ne.symm realTarget, view, jungleParentDictionaryView, rootNil,
            attachedSourceParent, sourceNodeValue]
        | some node =>
          by_cases target : node = y
          · subst node
            simp [attachedSourceParent, attachedParent, sourceNodeValue]
          · have different : memory.label (some node) ≠ memory.label (some y) := by
              intro same
              exact target (Option.some.inj (memory.label_injective same))
            simp [different, view, jungleParentDictionaryView, memory.parent_read,
              attachedSourceParent, attachedParent, target, sourceNodeValue] }
  refine ⟨result, rfl, rfl, ?_⟩
  exact congrArg Value.reference addressEqual

theorem initialAttached_graphGuard_false [DecidableEq V] {J : Jungle V}
    {heap detached after : Heap} (memory : JungleMemory J heap) (x y : V)
    (rootNil : memory.parents (memory.label none) = some .none)
    (typed : LevelDictionaryTyped heap (.reference memory.treeAddress))
    (forwardCross : J.post (some x) < J.pre (some y))
    (remove : TreeRemoveWriteRun heap (.reference memory.treeAddress)
      (memory.label (J.parent y)) (memory.label (some y)) (memory.label none) detached)
    (add : TreeAddWriteRun detached (.reference memory.treeAddress)
      (memory.label (some x)) (memory.label (some y)) (memory.label none) after)
    (path : List (Option V)) (root : Option V)
    (seek : TreeLcaSeekRun (jungleSourceParent J) none path (some x) root) :
    HeapTreeAncestorRun after (.reference memory.treeAddress)
      (.integer (memory.label (some y))) (.integer (memory.label root)) false := by
  obtain ⟨next, labels, tree, _⟩ := initialAttached_parentMemory memory x y rootNil typed remove add
  have run := attached_initial_heapGuard_false J x y forwardCross path root seek after next
  simpa [labels, tree] using run

end LNF.Reducible.DfsD3
