module
public import SelfcoreChainLabelCounting
public import NumericMultinomialWeights
public import WeightedSelectionSieve
public import MarkedColumnCoverage

@[expose] public section

/-! Exact independent chain label counts grouped by ordinary pool populations.
The binomial-product coefficient is the literal sequential multinomial loop. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

noncomputable def selfcoreChainProfileWeight (vertices : FiniteListing V) (h m : V)
    (depth : Nat) (markEntry : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth + 2))) : Int := by
  classical
  exact if 0 < (counts ⟨depth + 1, by omega⟩).val then
    (((finListing (depth + 1)).elements.map (fun i =>
      if i.val = depth ∧ markEntry = true then 1 else (counts i.succ).val)).prod : Nat)
  else 0

theorem selfcore_chain_whole_label_profile_count (vertices : FiniteListing V) {h m : V}
    (different : m ≠ h) (depth : Nat) (markEntry : Bool) :
    (finiteCardinality ⟨selfcoreChainFrameListing vertices different depth markEntry⟩ : Int) =
      ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m)
        (finListing (depth + 2))).elements.map (fun counts =>
        (numericPopulationSequentialCoefficient
          (selfcoreChainOrdinaryListing vertices h m).elements.length
          (finListing (depth + 2)).elements (fun i => (counts i).val) : Int) *
          selfcoreChainProfileWeight vertices h m depth markEntry counts)).sum := by
  classical
  let ordinary := selfcoreChainOrdinaryListing vertices h m
  let classes := finListing (depth + 2)
  let weight := fun tag : SelfcoreChainOrdinary h m → Fin (depth + 2) =>
    (((finListing (depth + 1)).elements.map (fun i =>
      if i.val = depth ∧ markEntry = true then 1 else
        (tagFiberListing ordinary tag i.succ).elements.length)).prod : Nat)
  rw [selfcore_chain_whole_label_frame_count vertices different depth markEntry,
    ← sum_map_nat_cast]
  change ((subtypeListing (generalPiListing ordinary (fun _ => classes))
    (fun tag => ∃ a, tag a = ⟨depth + 1, by omega⟩)).elements.map
      (fun tag => (weight tag.val : Int))).sum = _
  rw [weighted_subtype_sum_integer (generalPiListing ordinary (fun _ => classes))
    (fun tag => ∃ a, tag a = ⟨depth + 1, by omega⟩) (fun tag => (weight tag : Int))]
  have grouped := color_population_vector_weighted_grouping ordinary classes
    (selfcoreChainProfileWeight vertices h m depth markEntry)
  have evaluated :
      ((generalPiListing ordinary (fun _ => classes)).elements.map (fun tag =>
        if ∃ a, tag a = ⟨depth + 1, by omega⟩ then (weight tag : Int) else 0)).sum =
      ((generalPiListing ordinary (fun _ => classes)).elements.map (fun tag =>
        selfcoreChainProfileWeight vertices h m depth markEntry
          (colorPopulationVector ordinary tag))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro tag _
    have positive : 0 < (tagFiberListing ordinary tag ⟨depth + 1, by omega⟩).elements.length ↔
        ∃ a, tag a = ⟨depth + 1, by omega⟩ := by
      have size : (tagFiberListing ordinary tag ⟨depth + 1, by omega⟩).elements.length =
          selectionSize ordinary.elements (fun a => tag a = ⟨depth + 1, by omega⟩) :=
        selection_size_listing ordinary _
      rw [size]
      exact selection_size_positive_iff_exists ordinary _
    unfold selfcoreChainProfileWeight
    change (if ∃ a, tag a = ⟨depth + 1, by omega⟩ then (weight tag : Int) else 0) =
      (if 0 < (tagFiberListing ordinary tag ⟨depth + 1, by omega⟩).elements.length
        then (weight tag : Int) else 0)
    by_cases hit : ∃ a, tag a = ⟨depth + 1, by omega⟩
    · rw [ite_eq_left hit, ite_eq_left (positive.mpr hit)]
    · rw [ite_eq_right hit, ite_eq_right (fun p => hit (positive.mp p))]
  refine evaluated.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [color_population_vector_coefficient_numeric,
    ← numeric_population_sequential_coefficient_exact]

end ReducibleFlow.Formal

