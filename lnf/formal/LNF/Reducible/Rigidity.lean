module

public import LNF.Reducible.Climb

public section

/-! D2's structural consequences, without a backend correctness assumption.
The moved region is an old or new subtree and all outside parents agree.
Actual root paths, ancestry, and the tree/back tests are stable outside it. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

def DownClosed (J : Jungle V) (moved : V → Prop) : Prop :=
  ∀ a b, J.Anc a b → moved a → moved b

@[expose] def SubtreeRegion (old new : Jungle V) (moved : V → Prop) : Prop :=
  (∃ root, ∀ v, moved v ↔ old.Anc root v) ∨
  (∃ root, ∀ v, moved v ↔ new.Anc root v)

theorem subtree_down_closed (J : Jungle V) (moved : V → Prop) (root : V)
    (subtree : ∀ v, moved v ↔ J.Anc root v) : DownClosed J moved := by
  intro a b ancestor included
  exact (subtree b).mpr (ancestor_trans ((subtree a).mp included) ancestor)

/-- Concrete upward root path, including the real source and the virtual root. -/
def rootPathUp (J : Jungle V) (node : Option V) : List (Option V) :=
  match node with
  | none => [none]
  | some v => some v :: rootPathUp J (J.parent v)
termination_by J.pre node
decreasing_by exact J.parent_strict v

theorem rootPathUp_none (J : Jungle V) : rootPathUp J none = [none] := by rw [rootPathUp]

theorem rootPathUp_some (J : Jungle V) (v : V) :
    rootPathUp J (some v) = some v :: rootPathUp J (J.parent v) := by rw [rootPathUp]

theorem outside_parent_outside (old new : Jungle V) (moved : V → Prop)
    (closed : DownClosed old moved) (parents : ∀ v, ¬ moved v → old.parent v = new.parent v)
    {v p : V} (outside : ¬ moved v) (edge : new.realTreeEdge p v) : ¬ moved p := by
  have oldEdge : old.realTreeEdge p v := (parents v outside).trans edge
  intro included
  exact outside (closed p v (reach_edge oldEdge) included)

/-- Outside root paths agree even if DFS timestamps are renumbered. -/
theorem outside_root_path_eq_closed (old new : Jungle V) (moved : V → Prop)
    (closed : DownClosed old moved) (parents : ∀ v, ¬ moved v → old.parent v = new.parent v)
    (v : V) (outside : ¬ moved v) : rootPathUp old (some v) = rootPathUp new (some v) := by
  rw [rootPathUp_some, rootPathUp_some, ← parents v outside]
  congr 1
  cases parent : old.parent v with
  | none => rw [rootPathUp_none, rootPathUp_none]
  | some p =>
    have pOutside : ¬ moved p := by
      intro included
      exact outside (closed p v (reach_edge parent) included)
    exact outside_root_path_eq_closed old new moved closed parents p pOutside
termination_by old.pre (some v)
decreasing_by
  have smaller := old.parent_strict v
  rw [parent] at smaller
  exact smaller

theorem outside_ancestry_iff_closed (old new : Jungle V) (moved : V → Prop)
    (closed : DownClosed old moved) (parents : ∀ v, ¬ moved v → old.parent v = new.parent v)
    (a v : V) (outside : ¬ moved v) : old.Anc a v ↔ new.Anc a v := by
  constructor
  · intro walk
    revert outside
    induction walk with
    | refl => intro _; exact Reach.refl
    | @tail p q history edge ih =>
      intro qOutside
      have pOutside : ¬ moved p := fun included => qOutside (closed p q (reach_edge edge) included)
      have newEdge : new.realTreeEdge p q := (parents q qOutside).symm.trans edge
      exact Reach.tail (ih pOutside) newEdge
  · intro walk
    revert outside
    induction walk with
    | refl => intro _; exact Reach.refl
    | @tail p q history edge ih =>
      intro qOutside
      have oldEdge : old.realTreeEdge p q := (parents q qOutside).trans edge
      have pOutside : ¬ moved p := fun included => qOutside (closed p q (reach_edge oldEdge) included)
      exact Reach.tail (ih pOutside) oldEdge

/-- The source lemma's exact root-path conclusion under either D2 direction. -/
theorem outside_moved_rigid (old new : Jungle V) (moved : V → Prop)
    (region : SubtreeRegion old new moved) (parents : ∀ v, ¬ moved v → old.parent v = new.parent v)
    (v : V) (outside : ¬ moved v) :
    rootPathUp old (some v) = rootPathUp new (some v) ∧ ∀ a, old.Anc a v ↔ new.Anc a v := by
  rcases region with ⟨root, subtree⟩ | ⟨root, subtree⟩
  · have closed := subtree_down_closed old moved root subtree
    exact ⟨outside_root_path_eq_closed old new moved closed parents v outside,
      fun a => outside_ancestry_iff_closed old new moved closed parents a v outside⟩
  · have closed := subtree_down_closed new moved root subtree
    have reversed : ∀ w, ¬ moved w → new.parent w = old.parent w := fun w outside => (parents w outside).symm
    exact ⟨(outside_root_path_eq_closed new old moved closed reversed v outside).symm,
      fun a => (outside_ancestry_iff_closed new old moved closed reversed a v outside).symm⟩

theorem outside_moved_ancestry_iff (old new : Jungle V) (moved : V → Prop)
    (region : SubtreeRegion old new moved) (parents : ∀ v, ¬ moved v → old.parent v = new.parent v)
    (a v : V) (outside : ¬ moved v) : old.Anc a v ↔ new.Anc a v :=
  (outside_moved_rigid old new moved region parents v outside).2 a

theorem outside_tree_iff (old new : Jungle V) (moved : V → Prop)
    (parents : ∀ v, ¬ moved v → old.parent v = new.parent v) (a b : V) (outside : ¬ moved b) :
    old.realTreeEdge a b ↔ new.realTreeEdge a b := by
  change old.parent b = some a ↔ new.parent b = some a
  rw [parents b outside]

/-- Every real outside ancestor of a moved vertex occurs above a reattachment parent. -/
theorem moved_ancestor_reattachment (J : Jungle V) (moved : V → Prop) (h z : V)
    (outside : ¬ moved h) (included : moved z) (ancestor : J.Anc h z) :
    ∃ v p, moved v ∧ J.parent v = some p ∧ ¬ moved p ∧ J.Anc h p := by
  revert included
  induction ancestor with
  | refl => intro included; exact False.elim (outside included)
  | @tail p q history edge ih =>
    intro qIncluded
    by_cases pIncluded : moved p
    · exact ih pIncluded
    · exact ⟨q, p, qIncluded, edge, pIncluded, history⟩

variable [DecidableEq V]

/-- The two classifiers actually consumed by collapse are preserved. -/
theorem outside_collapse_tests (I K : CollapseInputs V) (moved : V → Prop)
    (region : SubtreeRegion I.jungle K.jungle moved)
    (parents : ∀ v, ¬ moved v → I.jungle.parent v = K.jungle.parent v)
    (a b : V) (aOutside : ¬ moved a) (bOutside : ¬ moved b) :
    (I.jungle.realTreeEdge a b ↔ K.jungle.realTreeEdge a b) ∧ staticBack I a b = staticBack K a b := by
  refine ⟨outside_tree_iff I.jungle K.jungle moved parents a b bOutside, ?_⟩
  have ancestors := outside_moved_ancestry_iff I.jungle K.jungle moved region parents b a aOutside
  apply Bool.eq_iff_iff.mpr
  rw [staticBack_iff, staticBack_iff, ancestors]

/-- Forward/cross status also follows from the unchanged ancestry and parent tests. -/
theorem outside_classifier_same (old new : Jungle V) (moved : V → Prop)
    (region : SubtreeRegion old new moved) (parents : ∀ v, ¬ moved v → old.parent v = new.parent v)
    (a b : V) (aOutside : ¬ moved a) (bOutside : ¬ moved b) : classify old a b = classify new a b := by
  have tree := outside_tree_iff old new moved parents a b bOutside
  have ab := outside_moved_ancestry_iff old new moved region parents a b bOutside
  have ba := outside_moved_ancestry_iff old new moved region parents b a aOutside
  have sameGuards : ∀ kind, ClassGuards old kind a b ↔ ClassGuards new kind a b := by
    intro kind
    cases kind <;> simp only [ClassGuards, tree, ab, ba]
  have oldGuards := (classifier_guards old a b (classify old a b)).mp rfl
  exact ((classifier_guards new a b (classify old a b)).mpr ((sameGuards _).mp oldGuards)).symm

end LNF.Reducible