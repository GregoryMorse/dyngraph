module
public import MarkedReachableAssemblyRelabeling
public import SubsetRelabeling
public import HeaderSinkLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

def coloredSumLabelIso {A B : Type u} {C D : Type w} (first : LabelIso A C) (second : LabelIso B D) :
    LabelIso (Sum A B) (Sum C D) where
  forward := Sum.map first.forward second.forward
  backward := Sum.map first.backward second.backward
  left_inverse := by
    intro value
    cases value with
    | inl a => exact congrArg Sum.inl (first.left_inverse a)
    | inr b => exact congrArg Sum.inr (second.left_inverse b)
  right_inverse := by
    intro value
    cases value with
    | inl c => exact congrArg Sum.inl (first.right_inverse c)
    | inr d => exact congrArg Sum.inr (second.right_inverse d)

def canonicalSinkColor {unmarked marked : Nat} : Sum (Fin marked) (Fin (unmarked + 1)) → Prop
  | .inl _ => True
  | .inr _ => False

noncomputable def MarkedReachableAssemblyNumber (a unmarked marked k : Nat) : Int :=
  fixedReachableMarkedSinkPoolAssemblyCount (finListing a)
    (sumListing (finListing marked) (finListing (unmarked + 1)))
    (.inr ⟨0, Nat.zero_lt_succ unmarked⟩) canonicalSinkColor k

noncomputable def coloredCanonicalLabels {h : V} {marked : V → Prop}
    (outside : ¬ marked h) (vertices : FiniteListing V) :
    LabelIso V (Sum (Fin (splitSelectedListing vertices marked).elements.length)
      (Fin ((splitComplementListing vertices marked).elements.length - 1 + 1))) := by
  let selected := splitSelectedListing vertices marked
  let complement := splitComplementListing vertices marked
  have positive := finite_listing_positive complement ⟨h, outside⟩
  let left := equalSizeLabelIso selected (finListing selected.elements.length)
    (fin_listing_length selected.elements.length).symm
  let right := equalSizeRootedLabelIso complement (finListing (complement.elements.length - 1 + 1))
    (by rw [fin_listing_length]; omega) ⟨h, outside⟩ ⟨0, Nat.zero_lt_succ _⟩
  exact (predicateLabelIso marked).trans (coloredSumLabelIso left right)

theorem colored_canonical_labels_root {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (vertices : FiniteListing V) :
    (coloredCanonicalLabels outside vertices).forward h = .inr ⟨0, Nat.zero_lt_succ _⟩ := by
  classical
  change Sum.map _ _ (predicateSplit marked h) = _
  unfold predicateSplit
  rw [dif_neg outside]
  change Sum.inr _ = Sum.inr _
  exact congrArg Sum.inr (equal_size_rooted_labels _ _ _)

theorem colored_canonical_labels_color {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (vertices : FiniteListing V) (v : V) :
    canonicalSinkColor ((coloredCanonicalLabels outside vertices).forward v) ↔ marked v := by
  classical
  change canonicalSinkColor (Sum.map _ _ (predicateSplit marked v)) ↔ marked v
  unfold predicateSplit
  by_cases selected : marked v
  · rw [dif_pos selected]
    exact ⟨fun _ => selected, fun _ => True.intro⟩
  · rw [dif_neg selected]
    exact ⟨False.elim, fun impossible => False.elim (selected impossible)⟩

theorem fixed_reachable_marked_sink_pool_count_by_color_sizes {h : V} {marked : V → Prop}
    (outside : ¬ marked h) (a : Nat) (vertices : FiniteListing V) (k : Nat) :
    fixedReachableMarkedSinkPoolAssemblyCount (finListing a) vertices h marked k =
      MarkedReachableAssemblyNumber a ((splitComplementListing vertices marked).elements.length - 1)
        (splitSelectedListing vertices marked).elements.length k :=
  fixed_reachable_marked_sink_pool_count_relabel (finListing a) vertices _
    (coloredCanonicalLabels outside vertices) (colored_canonical_labels_root outside vertices)
    marked canonicalSinkColor (colored_canonical_labels_color outside vertices) k

end ReducibleFlow.Formal

