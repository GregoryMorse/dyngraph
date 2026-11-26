module
public import TwoColorSubsetLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

def twoColorPredicateLabels : LabelIso (Sum V W → Prop) ((V → Prop) × (W → Prop)) where
  forward := fun selected => (fun v => selected (.inl v), fun w => selected (.inr w))
  backward := fun pair => Sum.elim pair.fst pair.snd
  left_inverse := by intro selected; funext v; cases v <;> rfl
  right_inverse := fun _ => rfl

theorem subset_listing_integer_size_sum (vertices : FiniteListing V) (weight : Nat → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
      weight (selectionSize vertices.elements selected))).sum =
      IntPrefixSum (vertices.elements.length + 1) (fun k => (Binomial vertices.elements.length k : Int) * weight k) := by
  have elements : (predicateListing vertices.elements vertices.complete).elements = predicateCandidates vertices.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)
  rw [elements]
  exact subset_integer_size_sum vertices weight

theorem two_color_subset_integer_size_sum (first : FiniteListing V) (second : FiniteListing W)
    (weight : Nat → Nat → Int) :
    ((productListing (predicateListing first.elements first.complete)
      (predicateListing second.elements second.complete)).elements.map (fun pair =>
        weight (selectionSize first.elements pair.fst) (selectionSize second.elements pair.snd))).sum =
      IntPrefixSum (first.elements.length + 1) (fun i => (Binomial first.elements.length i : Int) *
        IntPrefixSum (second.elements.length + 1) (fun j => (Binomial second.elements.length j : Int) * weight i j)) := by
  rw [weighted_product_sum_integer]
  have rows := congrArg List.sum (List.map_congr_left
    (l := (predicateListing first.elements first.complete).elements)
    (fun selected _ => subset_listing_integer_size_sum second (weight (selectionSize first.elements selected))))
  exact rows.trans (subset_listing_integer_size_sum first (fun i =>
    IntPrefixSum (second.elements.length + 1) (fun j => (Binomial second.elements.length j : Int) * weight i j)))

theorem colored_sink_subset_convolution_two_colors (a : Nat) (firstVertices : FiniteListing V)
    (secondVertices : FiniteListing W) (first : V → Prop) (second : W → Prop) (k : Nat) :
    coloredSinkSubsetConvolution a (sumListing unitListing (sumListing firstVertices secondVertices))
      twoColorVertexMarks k (sumNonrootBlock (Sum.elim first second)) =
      coloredSinkBlockConvolution a
        (splitSelectedListing firstVertices first).elements.length
        (splitSelectedListing secondVertices second).elements.length
        (splitComplementListing firstVertices first).elements.length
        (splitComplementListing secondVertices second).elements.length k
        ((splitSelectedListing firstVertices first).elements.length +
          (splitSelectedListing secondVertices second).elements.length + 1) := by
  dsimp only [coloredSinkSubsetConvolution]
  rw [two_color_selected_unmarked_count, two_color_selected_marked_count,
    two_color_complement_unmarked_count, two_color_complement_marked_count,
    option_listing_size, two_color_selected_size]

theorem marked_sink_two_color_subset_pair_sum (a : Nat) (firstVertices : FiniteListing V)
    (secondVertices : FiniteListing W) (k : Nat) :
    (2 ^ (a * k) : Nat) * markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
      firstVertices.elements.length secondVertices.elements.length k =
      ((productListing (predicateListing firstVertices.elements firstVertices.complete)
        (predicateListing secondVertices.elements secondVertices.complete)).elements.map (fun pair =>
        coloredSinkBlockConvolution a
          (splitSelectedListing firstVertices pair.fst).elements.length
          (splitSelectedListing secondVertices pair.snd).elements.length
          (splitComplementListing firstVertices pair.fst).elements.length
          (splitComplementListing secondVertices pair.snd).elements.length k
          ((splitSelectedListing firstVertices pair.fst).elements.length +
            (splitSelectedListing secondVertices pair.snd).elements.length + 1))).sum := by
  have actual := fixed_marked_sink_colored_subset_convolution
    (h := Sum.inl ()) (marked := twoColorVertexMarks)
    (show ¬ twoColorVertexMarks (Sum.inl () : Sum Unit (Sum V W)) from fun impossible => impossible)
    a (sumListing unitListing (sumListing firstVertices secondVertices)) k
  rw [two_color_unmarked_count, two_color_marked_count] at actual
  refine actual.trans ?_
  let iso := (twoColorPredicateLabels (V := V) (W := W)).symm.trans (sumNonrootBlockLabels (Sum V W))
  have reindex := weighted_sum_relabel_integer
    (productListing (predicateListing firstVertices.elements firstVertices.complete)
      (predicateListing secondVertices.elements secondVertices.complete))
    (nonrootBlockListing (sumListing unitListing (sumListing firstVertices secondVertices)) (Sum.inl ()))
    iso
    (fun pair => coloredSinkBlockConvolution a
      (splitSelectedListing firstVertices pair.fst).elements.length
      (splitSelectedListing secondVertices pair.snd).elements.length
      (splitComplementListing firstVertices pair.fst).elements.length
      (splitComplementListing secondVertices pair.snd).elements.length k
      ((splitSelectedListing firstVertices pair.fst).elements.length +
        (splitSelectedListing secondVertices pair.snd).elements.length + 1))
    (coloredSinkSubsetConvolution a (sumListing unitListing (sumListing firstVertices secondVertices)) twoColorVertexMarks k)
    (fun pair => (colored_sink_subset_convolution_two_colors a firstVertices secondVertices pair.fst pair.snd k).symm)
  exact reindex.symm

noncomputable def markedPoolReachDecomposition (a unmarked marked k : Nat) : Int :=
  IntPrefixSum (unmarked + 1) (fun i => (Binomial unmarked i : Int) *
    IntPrefixSum (marked + 1) (fun j => (Binomial marked j : Int) *
      coloredSinkBlockConvolution a i j (unmarked - i) (marked - j) k (i + j + 1)))

theorem marked_sink_pool_reachable_binomial_decomposition (a unmarked marked k : Nat) :
    (2 ^ (a * k) : Nat) * markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k =
      markedPoolReachDecomposition a unmarked marked k := by
  have actual := marked_sink_two_color_subset_pair_sum a (finListing unmarked) (finListing marked) k
  rw [fin_listing_length, fin_listing_length] at actual
  refine actual.trans ?_
  have sizes : ∀ {T : Type} (n : Nat) (vertices : FiniteListing T) (size : vertices.elements.length = n) (selected : T → Prop),
      (splitComplementListing vertices selected).elements.length = n - selectionSize vertices.elements selected := by
    intro T n vertices size selected
    have split := subset_and_complement_size vertices selected
    rw [selection_size_listing, size] at split
    change (subtypeListing vertices (fun v => ¬ selected v)).elements.length = _
    omega
  have terms : ∀ pair : (Fin unmarked → Prop) × (Fin marked → Prop),
      coloredSinkBlockConvolution a
        (splitSelectedListing (finListing unmarked) pair.fst).elements.length
        (splitSelectedListing (finListing marked) pair.snd).elements.length
        (splitComplementListing (finListing unmarked) pair.fst).elements.length
        (splitComplementListing (finListing marked) pair.snd).elements.length k
        ((splitSelectedListing (finListing unmarked) pair.fst).elements.length +
          (splitSelectedListing (finListing marked) pair.snd).elements.length + 1) =
      coloredSinkBlockConvolution a
        (selectionSize (finListing unmarked).elements pair.fst) (selectionSize (finListing marked).elements pair.snd)
        (unmarked - selectionSize (finListing unmarked).elements pair.fst)
        (marked - selectionSize (finListing marked).elements pair.snd) k
        (selectionSize (finListing unmarked).elements pair.fst + selectionSize (finListing marked).elements pair.snd + 1) := by
    intro pair
    simp only [splitSelectedListing, selection_size_listing]
    rw [sizes unmarked (finListing unmarked) (fin_listing_length unmarked),
      sizes marked (finListing marked) (fin_listing_length marked)]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (productListing (predicateListing (finListing unmarked).elements (finListing unmarked).complete)
      (predicateListing (finListing marked).elements (finListing marked).complete)).elements)
    (fun pair _ => terms pair))
  exact changed.trans (by
    have grouped := two_color_subset_integer_size_sum (finListing unmarked) (finListing marked)
      (fun i j => coloredSinkBlockConvolution a i j (unmarked - i) (marked - j) k (i + j + 1))
    rw [fin_listing_length, fin_listing_length] at grouped
    exact grouped)

end ReducibleFlow.Formal

