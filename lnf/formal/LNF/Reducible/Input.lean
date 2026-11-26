module

public import LNF.Reducible.Dominance
public import Reducibility
import Dominator
import LNF.Dominance

public section

/-! The source configuration contract for Boolean collapse inputs, and the
Hecht--Ullman edge-partition characterization on the augmented graph. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

structure ValidInput (I : CollapseInputs V) : Prop where
  realTree : ∀ a b, I.jungle.realTreeEdge a b → I.edge a b = true
  dfs : ∀ a b, collapseGraph I a b →
    Reach (parentEdge I.jungle.parent) a b ∨ Reach (parentEdge I.jungle.parent) b a ∨
      I.jungle.post b < I.jungle.pre a

@[expose] def configurationOfInput (I : CollapseInputs V) (valid : ValidInput I) : Configuration V where
  edge := fun a b => I.edge a b = true
  jungle := I.jungle
  real_tree_edges := valid.realTree
  dfs_valid := valid.dfs

@[expose] noncomputable def inputsOfConfiguration (C : Configuration V) (vertices : List V) : CollapseInputs V := by
  classical
  exact ⟨vertices, fun a b => decide (C.edge a b), C.jungle⟩

theorem inputs_edge_exact (C : Configuration V) (vertices : List V) (a b : V) :
    (inputsOfConfiguration C vertices).edge a b = true ↔ C.edge a b := by
  classical
  simp [inputsOfConfiguration]

theorem inputs_augmented_exact (C : Configuration V) (vertices : List V) :
    collapseGraph (inputsOfConfiguration C vertices) = augmented C.edge C.jungle := by
  classical
  funext a b
  apply propext
  simp [collapseGraph, augmented, inputsOfConfiguration]

theorem inputs_valid (C : Configuration V) (vertices : List V) :
    ValidInput (inputsOfConfiguration C vertices) := by
  constructor
  · intro a b edge
    exact (inputs_edge_exact C vertices a b).mpr (C.real_tree_edges a b edge)
  · intro a b edge
    rw [inputs_augmented_exact] at edge
    exact C.dfs_valid a b edge

theorem reach_avoid_if_no_suffix (E : V → V → Prop) (root x target : V)
    (walk : Reach E root target) (noSuffix : ¬ Reach E x target) :
    Reach (deleteVertex E x) root target := by
  induction walk with
  | refl => exact Reach.refl
  | @tail a b history edge ih =>
    have earlier : ¬ Reach E x a := fun suffix => noSuffix (Reach.tail suffix edge)
    have sourceDifferent : a ≠ x := by intro same; subst a; exact earlier Reach.refl
    have targetDifferent : b ≠ x := by intro same; subst b; exact noSuffix Reach.refl
    exact Reach.tail (ih earlier) ⟨sourceDifferent, targetDifferent, edge⟩

theorem augmented_dominator_ancestor (I : CollapseInputs V) (valid : ValidInput I) (h v : V)
    (dominates : Dominates (collapseGraph I) none (some h) (some v)) : I.jungle.Anc h v := by
  classical
  by_cases ancestor : I.jungle.Anc h v
  · exact ancestor
  · have noSuffix : ¬ Reach (parentEdge I.jungle.parent) (some h) (some v) :=
      fun suffix => ancestor (real_tree_project suffix)
    have avoids := reach_avoid_if_no_suffix (parentEdge I.jungle.parent) none (some h) (some v)
      (I.jungle.spans v) noSuffix
    have graphAvoids : Reach (deleteVertex (collapseGraph I) (some h)) none (some v) :=
      reach_mono (fun _ _ edge =>
        ⟨edge.1, edge.2.1, tree_edge_augmented (configurationOfInput I valid) edge.2.2⟩) avoids
    rcases dominates with root | target | noWalk
    · contradiction
    · have same := Option.some.inj target
      subst v
      exact False.elim (ancestor (ancestor_refl I.jungle h))
    · exact False.elim (noWalk graphAvoids)

theorem strict_rank_acyclic (E : V → V → Prop) (rank : V → Nat)
    (decreases : ∀ a b, E a b → rank b < rank a) : Acyclic E := by
  have walkBound : ∀ {a b}, Reach E a b → rank b ≤ rank a := by
    intro a b walk
    induction walk with
    | refl => exact Nat.le_refl _
    | @tail p q _ edge ih => exact Nat.le_trans (Nat.le_of_lt (decreases p q edge)) ih
  intro a b edge cycle
  have strict := decreases a b edge
  have reverse := walkBound cycle
  omega

theorem hu_retains_tree_edges (I : CollapseInputs V) (valid : ValidInput I)
    (F : Option V → Option V → Prop)
    (omitted : ∀ a b, collapseGraph I a b → ¬ F a b → Dominates (collapseGraph I) none b a)
    (a b : Option V) (tree : parentEdge I.jungle.parent a b) : F a b := by
  classical
  by_cases retained : F a b
  · exact retained
  · have dominates := omitted a b (tree_edge_augmented (configurationOfInput I valid) tree) retained
    obtain ⟨v, rfl, parent⟩ := tree
    cases a with
    | none =>
      have impossible := (dominates_at_root_iff (collapseGraph I) none (some v)).mp dominates
      contradiction
    | some p =>
      have ancestor := augmented_dominator_ancestor I valid v p dominates
      have lower := ((ancestor_iff_interval I.jungle v p).mp ancestor).1
      have strict := I.jungle.parent_strict v
      rw [parent] at strict
      omega

variable [DecidableEq V]

@[expose] def BackDominated (I : CollapseInputs V) : Prop :=
  ∀ w h, I.edge w h = true → staticBack I w h = true →
    Dominates (collapseGraph I) none (some h) (some w)

theorem augmented_hu_back_dominated (I : CollapseInputs V) (valid : ValidInput I)
    (reducible : HUreducible (collapseGraph I) none) : BackDominated I := by
  obtain ⟨F, _, acyclic, omitted⟩ := reducible
  have retainedTree := hu_retains_tree_edges I valid F omitted
  intro w h edge back
  have ancestor := ((staticBack_iff I w h).mp back).2
  have walk : Reach F (some h) (some w) := reach_mono retainedTree (real_tree_lift ancestor)
  have excluded : ¬ F (some w) (some h) := fun closing => acyclic _ _ closing walk
  exact omitted _ _ (Or.inl ⟨w, h, rfl, rfl, edge⟩) excluded

theorem back_dominated_augmented_hu (I : CollapseInputs V) (valid : ValidInput I)
    (backDom : BackDominated I) : HUreducible (collapseGraph I) none := by
  let F : Option V → Option V → Prop := fun a b => collapseGraph I a b ∧ I.jungle.post b < I.jungle.post a
  refine ⟨F, fun _ _ edge => edge.1, strict_rank_acyclic F I.jungle.post (fun _ _ edge => edge.2), ?_⟩
  intro a b edge excluded
  have notDecreasing : ¬ I.jungle.post b < I.jungle.post a := fun order => excluded ⟨edge, order⟩
  rcases edge with ⟨w, v, source, target, real⟩ | ⟨source, v, target, _⟩
  · subst a
    subst b
    by_cases self : w = v
    · subst v
      exact dominates_self _ _ _
    · rcases edge_ancestry_cases (configurationOfInput I valid) real with forward | back | cross
      · have order := ((proper_ancestor_interval I.jungle self).mp forward).2
        exact False.elim (notDecreasing order)
      · exact backDom w v real ((staticBack_iff I w v).mpr ⟨self, back⟩)
      · exact False.elim (notDecreasing (Nat.lt_trans cross (I.jungle.interval_valid (some w))))
  · subst a
    subst b
    have upper := ((I.jungle.ancestry_intervals none (some v)).mp (I.jungle.spans v)).2
    have unequal : I.jungle.post (some v) ≠ I.jungle.post none := by
      intro same
      have impossible := I.jungle.post_injective _ _ same
      contradiction
    exact False.elim (notDecreasing (Nat.lt_of_le_of_ne upper unequal))

theorem augmented_hu_iff_back_dominated (I : CollapseInputs V) (valid : ValidInput I) :
    HUreducible (collapseGraph I) none ↔ BackDominated I :=
  ⟨augmented_hu_back_dominated I valid, back_dominated_augmented_hu I valid⟩

end LNF.Reducible