module
public import GgfInvariantCutCounts
public import ArithmeticPermutationClassWeights

@[expose] public section

/-! Full permutations preserving a cut are exactly independent
permutations of its two actual carriers, with both inverse maps. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev GgfCutPermutation (selected : V → Prop) :=
  {permutation : LabelIso V V // ∀ v, selected v ↔ selected (permutation.forward v)}

def ggfCutPermutationSelected {selected : V → Prop} (permutation : GgfCutPermutation selected) :
    InvariantPredicate permutation.val := ⟨selected, permutation.property⟩

def ggfCutPermutationSplit {selected : V → Prop} (permutation : GgfCutPermutation selected) :
    LabelIso {v // selected v} {v // selected v} × LabelIso {v // ¬ selected v} {v // ¬ selected v} :=
  (invariantSubsetPermutation permutation.val (ggfCutPermutationSelected permutation),
    invariantSubsetPermutation permutation.val (complementInvariantPredicate permutation.val (ggfCutPermutationSelected permutation)))

noncomputable def ggfCutPermutationJoin {selected : V → Prop}
    (pair : LabelIso {v // selected v} {v // selected v} × LabelIso {v // ¬ selected v} {v // ¬ selected v}) :
    GgfCutPermutation selected := by
  classical
  let labels := predicateLabelIso selected
  refine ⟨labels.trans ((pair.fst.sum pair.snd).trans labels.symm), ?_⟩
  intro v
  by_cases inside : selected v
  · have next : selected ((labels.trans ((pair.fst.sum pair.snd).trans labels.symm)).forward v) := by
      change selected (predicateMerge ((pair.fst.sum pair.snd).forward (predicateSplit selected v)))
      unfold predicateSplit
      rw [dite_eq_left inside]
      exact (pair.fst.forward ⟨v, inside⟩).property
    exact ⟨fun _ => next, fun _ => inside⟩
  · have next : ¬ selected ((labels.trans ((pair.fst.sum pair.snd).trans labels.symm)).forward v) := by
      change ¬ selected (predicateMerge ((pair.fst.sum pair.snd).forward (predicateSplit selected v)))
      unfold predicateSplit
      rw [dite_eq_right inside]
      exact (pair.snd.forward ⟨v, inside⟩).property
    exact ⟨fun impossible => False.elim (inside impossible), fun impossible => False.elim (next impossible)⟩

theorem ggf_cut_permutation_join_split {selected : V → Prop} (permutation : GgfCutPermutation selected) :
    ggfCutPermutationJoin (ggfCutPermutationSplit permutation) = permutation := by
  classical
  apply Subtype.ext
  apply label_iso_ext
  intro v
  change predicateMerge (((ggfCutPermutationSplit permutation).fst.sum
    (ggfCutPermutationSplit permutation).snd).forward (predicateSplit selected v)) = permutation.val.forward v
  unfold predicateSplit
  by_cases inside : selected v
  · rw [dite_eq_left inside]
    rfl
  · rw [dite_eq_right inside]
    rfl

theorem ggf_cut_permutation_split_join {selected : V → Prop}
    (pair : LabelIso {v // selected v} {v // selected v} × LabelIso {v // ¬ selected v} {v // ¬ selected v}) :
    ggfCutPermutationSplit (ggfCutPermutationJoin pair) = pair := by
  classical
  apply Prod.ext
  · apply label_iso_ext
    intro v
    apply Subtype.ext
    change predicateMerge ((pair.fst.sum pair.snd).forward (predicateSplit selected v.val)) = (pair.fst.forward v).val
    unfold predicateSplit
    rw [dite_eq_left v.property]
    rfl
  · apply label_iso_ext
    intro v
    apply Subtype.ext
    change predicateMerge ((pair.fst.sum pair.snd).forward (predicateSplit selected v.val)) = (pair.snd.forward v).val
    unfold predicateSplit
    rw [dite_eq_right v.property]
    rfl

noncomputable def ggfCutPermutationListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (GgfCutPermutation selected) := subtypeListing (labelIsoListing vertices) _

theorem ggf_cut_permutation_whole_count (vertices : FiniteListing V) (selected : V → Prop) :
    (ggfCutPermutationListing vertices selected).elements.length =
      Factorial (subtypeListing vertices selected).elements.length *
        Factorial (subtypeListing vertices (fun v => ¬ selected v)).elements.length := by
  have counted := bijection_listing_length (ggfCutPermutationListing vertices selected)
    (productListing (labelIsoListing (subtypeListing vertices selected))
      (labelIsoListing (subtypeListing vertices (fun v => ¬ selected v))))
    ggfCutPermutationSplit ggfCutPermutationJoin ggf_cut_permutation_join_split ggf_cut_permutation_split_join
  exact counted.trans (by
    change (listProduct _ _).length = _
    rw [listProduct_length, label_iso_listing_factorial, label_iso_listing_factorial])

end ReducibleFlow.Formal

