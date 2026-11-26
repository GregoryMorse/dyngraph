module

public import LNF.Reducible.SourceDfsTreeWalk

public section

/-! Connect graph.Tree's actual attributeRead/dictionary reads to the parent walk.
    The current heap representation is ordinary input, never a desired result.
    Both directions of refinement are proved, so a source read execution
    cannot silently provide a different ancestor answer. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

universe u
variable {N : Type u}

@[expose] def sourceNodeValue (label : N → Int) : Option N → Value
  | none => .none
  | some node => .integer (label node)

theorem sourceNodeValue_injective (label : N → Int) (injective : Function.Injective label) :
    Function.Injective (sourceNodeValue label) := by
  intro first second same
  cases first <;> cases second <;> simp_all [sourceNodeValue]
  exact injective same

structure TreeParentMemory (parent : N → Option N) (heap : Heap) where
  label : N → Int
  label_injective : Function.Injective label
  tree : Value
  dictionary : Value
  attributeRead : readAttribute heap tree "pred" = some dictionary
  reads : ∀ node, readSubscript heap dictionary (.integer (label node)) =
    some (sourceNodeValue label (parent node))

inductive HeapTreeAncestorRun (heap : Heap) (tree target : Value) : Value → Bool → Prop where
  | nil : HeapTreeAncestorRun heap tree target .none false
  | hit (nonnull : target ≠ .none) : HeapTreeAncestorRun heap tree target target true
  | miss {current dictionary next : Value} {answer : Bool}
      (nonnull : current ≠ .none) (different : current ≠ target)
      (attributeRead : readAttribute heap tree "pred" = some dictionary)
      (read : readSubscript heap dictionary current = some next)
      (rest : HeapTreeAncestorRun heap tree target next answer) :
      HeapTreeAncestorRun heap tree target current answer

theorem treeAncestorRun_heap {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) (target : N) (current : Option N)
    (answer : Bool) (run : TreeAncestorRun parent target current answer) :
    HeapTreeAncestorRun heap memory.tree (.integer (memory.label target))
      (sourceNodeValue memory.label current) answer := by
  induction run with
  | nil => exact .nil
  | hit => exact .hit (by intro impossible; cases impossible)
  | @miss current answer different rest ih =>
    apply HeapTreeAncestorRun.miss (dictionary := memory.dictionary)
    · intro impossible; cases impossible
    · intro same
      exact different (memory.label_injective (Value.integer.inj same))
    · exact memory.attributeRead
    · exact memory.reads current
    · exact ih

theorem heapTreeAncestorRun_parent {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) (target : N) (current : Option N)
    (answer : Bool) (run : HeapTreeAncestorRun heap memory.tree (.integer (memory.label target))
      (sourceNodeValue memory.label current) answer) :
    TreeAncestorRun parent target current answer := by
  have general : ∀ value answer,
      HeapTreeAncestorRun heap memory.tree (.integer (memory.label target)) value answer →
      ∀ current, value = sourceNodeValue memory.label current →
        TreeAncestorRun parent target current answer := by
    intro value answer execution
    induction execution with
    | nil =>
      intro current same
      cases current with
      | none => exact .nil
      | some node => cases same
    | hit nonnull =>
      intro current same
      have equal : some target = current :=
        sourceNodeValue_injective memory.label memory.label_injective same
      cases equal
      exact .hit
    | @miss value dictionary next answer nonnull different attributeRead read rest ih =>
      intro current same
      cases current with
      | none => exact False.elim (nonnull same)
      | some node =>
        have dictionaryEqual : dictionary = memory.dictionary :=
          Option.some.inj (attributeRead.symm.trans memory.attributeRead)
        subst dictionary
        have nextEqual : next = sourceNodeValue memory.label (parent node) := by
          rw [same] at read
          exact Option.some.inj (read.symm.trans (memory.reads node))
        apply TreeAncestorRun.miss
        · intro equal
          subst node
          exact different same
        · exact ih (parent node) nextEqual
  exact general _ answer run current rfl

theorem heapTreeAncestorRun_value {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) (target current : N)
    (answer : Bool) (run : HeapTreeAncestorRun heap memory.tree (.integer (memory.label target))
      (.integer (memory.label current)) answer) :
    answer = true ↔ ReducibleFlow.Formal.Reach (treeParentEdge parent) target current :=
  treeAncestorRun_value parent target current answer
    (heapTreeAncestorRun_parent memory target (some current) answer run)

variable {V : Type u}

@[expose] def jungleParentMemory {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (rootNil : memory.parents (memory.label none) = some .none) :
    TreeParentMemory (jungleSourceParent J) heap where
  label := memory.label
  label_injective := memory.label_injective
  tree := .reference memory.treeAddress
  dictionary := .reference memory.parentAddress
  attributeRead := by simp [readAttribute, memory.tree_heap, memory.tree_parent]
  reads := by
    intro node
    cases node with
    | none => simp [readSubscript, memory.parent_heap, rootNil, jungleSourceParent, sourceNodeValue]
    | some node =>
      simp [readSubscript, memory.parent_heap, memory.parent_read, jungleSourceParent, sourceNodeValue]

theorem jungle_heapAncestorRun_exists [DecidableEq V] {J : Jungle V} {heap : Heap}
    (memory : JungleMemory J heap) (rootNil : memory.parents (memory.label none) = some .none)
    (target current : Option V) :
    ∃ answer, HeapTreeAncestorRun heap (.reference memory.treeAddress)
      (.integer (memory.label target)) (.integer (memory.label current)) answer := by
  obtain ⟨answer, run⟩ := jungle_ancestorRun_exists J target current
  exact ⟨answer, treeAncestorRun_heap (jungleParentMemory memory rootNil) target (some current) answer run⟩

theorem attached_initial_heapGuard_false [DecidableEq V] (J : Jungle V) (x y : V)
    (forwardCross : J.post (some x) < J.pre (some y)) (path : List (Option V))
    (result : Option V) (lcaSeek : TreeLcaSeekRun (jungleSourceParent J) none path (some x) result)
    (heap : Heap) (memory : TreeParentMemory (attachedSourceParent J x y) heap) :
    HeapTreeAncestorRun heap memory.tree (.integer (memory.label (some y)))
      (.integer (memory.label result)) false :=
  treeAncestorRun_heap memory (some y) (some result) false
    (attached_lca_initial_guard_false J x y forwardCross path result lcaSeek)

end LNF.Reducible.DfsD3
