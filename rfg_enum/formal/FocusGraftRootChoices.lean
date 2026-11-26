module
public import FocusTreeGrafting

@[expose] public section

namespace ReducibleFlow.Formal

open Classical

universe u
variable {V : Type u}

def FocusHasTwoRoots (forest : RootedFocusForest V) : Prop :=
  ∃ d e : V, d ≠ e ∧ forest.val d = none ∧ forest.val e = none

abbrev GraftRootBit (forest : RootedFocusForest V) :=
  {bit : Bool // bit = true ∨ FocusHasTwoRoots forest}

noncomputable def graftRootBitListing (forest : RootedFocusForest V) : FiniteListing (GraftRootBit forest) :=
  subtypeListing boolListing _

noncomputable def graftDirectSplit (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (direct : TreeDirectSet (focusTreeGraft vertices forest)) : ForestDirectSet forest × GraftRootBit forest := by
  classical
  refine (⟨fun v => direct.val (Sum.inr v), fun v => (direct.property (Sum.inr v)).imp id
    ((grafted_tree_internal_branch vertices forest v).mp)⟩, ⟨decide (direct.val (Sum.inl ())), ?_⟩)
  rcases direct.property (Sum.inl ()) with present | branch
  · exact Or.inl (by simp only [decide_eq_true present])
  · exact Or.inr ((grafted_tree_root_branch vertices forest).mp branch)

def graftDirectJoin (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (data : ForestDirectSet forest × GraftRootBit forest) : TreeDirectSet (focusTreeGraft vertices forest) :=
  ⟨(fun v => match v with | .inl _ => data.snd.val = true | .inr v => data.fst.val v), fun v => by
    cases v with
    | inl unit =>
      cases unit
      exact data.snd.property.imp id ((grafted_tree_root_branch vertices forest).mpr)
    | inr v => exact (data.fst.property v).imp id ((grafted_tree_internal_branch vertices forest v).mpr)⟩

theorem graft_direct_join_split (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (direct : TreeDirectSet (focusTreeGraft vertices forest)) :
    graftDirectJoin vertices forest (graftDirectSplit vertices forest direct) = direct := by
  classical
  apply Subtype.ext
  funext v
  cases v with
  | inl unit =>
    cases unit
    simp only [graftDirectJoin, graftDirectSplit]
    exact decide_eq_true_eq
  | inr v => rfl

theorem boolean_decide_true (bit : Bool) [Decidable (bit = true)] : decide (bit = true) = bit := by
  cases bit <;> simp

theorem graft_direct_split_join (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (data : ForestDirectSet forest × GraftRootBit forest) :
    graftDirectSplit vertices forest (graftDirectJoin vertices forest data) = data := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    simp only [graftDirectSplit, graftDirectJoin]
    exact @boolean_decide_true data.snd.val (Classical.propDecidable _)

noncomputable def graftDirectLabels (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    LabelIso (TreeDirectSet (focusTreeGraft vertices forest)) (ForestDirectSet forest × GraftRootBit forest) :=
  ⟨graftDirectSplit vertices forest, graftDirectJoin vertices forest,
    graft_direct_join_split vertices forest, graft_direct_split_join vertices forest⟩

theorem graft_root_bit_count (forest : RootedFocusForest V) :
    finiteCardinality ⟨graftRootBitListing forest⟩ = if FocusHasTwoRoots forest then 2 else 1 := by
  classical
  rw [cardinality_from_listing _ (graftRootBitListing forest), graftRootBitListing, subtypeListing_length]
  by_cases branch : FocusHasTwoRoots forest <;> simp [boolListing, branch]

/-- Only the new root contributes an extra choice. Its direct bit is free
exactly when the deleted forest has two or more components. -/
theorem grafted_tree_direct_count (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    finiteCardinality ⟨treeDirectListing (sumListing unitListing vertices) (focusTreeGraft vertices forest)⟩ =
      finiteCardinality ⟨forestDirectListing vertices forest⟩ *
        (if FocusHasTwoRoots forest then 2 else 1) := by
  let pairs := productListing (forestDirectListing vertices forest) (graftRootBitListing forest)
  rw [cardinality_bijection _ ⟨pairs⟩ (graftDirectSplit vertices forest) (graftDirectJoin vertices forest)
    (graft_direct_join_split vertices forest) (graft_direct_split_join vertices forest)]
  rw [cardinality_product ⟨forestDirectListing vertices forest⟩ ⟨graftRootBitListing forest⟩ ⟨pairs⟩,
    graft_root_bit_count]

theorem weighted_grafted_tree_sum (vertices : FiniteListing V) :
    weightedFocusTreeCount (sumListing unitListing vertices) (Sum.inl ()) =
      ((forestListing vertices).elements.map (fun forest =>
        finiteCardinality ⟨forestDirectListing vertices forest⟩ *
          (if FocusHasTwoRoots forest then 2 else 1))).sum := by
  have moved := weighted_sum_relabel (forestListing vertices)
    (rootedParentTreeListing (sumListing unitListing vertices) (Sum.inl ())) (focusGraftingLabels vertices)
    (fun forest => finiteCardinality ⟨forestDirectListing vertices forest⟩ *
      (if FocusHasTwoRoots forest then 2 else 1))
    (fun tree => finiteCardinality ⟨treeDirectListing (sumListing unitListing vertices) tree⟩)
    (fun forest => (grafted_tree_direct_count vertices forest).symm)
  exact moved.symm

end ReducibleFlow.Formal

