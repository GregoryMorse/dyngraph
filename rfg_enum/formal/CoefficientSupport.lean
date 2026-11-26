module
public import ExecutableMassBlockKernel
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {K : Type u} {X : Type w}

def uniqueTermKeys [DecidableEq K] : List K → List K
  | [] => []
  | key :: keys => if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key :: uniqueTermKeys keys

theorem mem_unique_term_keys [DecidableEq K] {key : K} (keys : List K) :
    key ∈ uniqueTermKeys keys ↔ key ∈ keys := by
  induction keys generalizing key with
  | nil => rfl
  | cons first keys ih =>
    rw [uniqueTermKeys]
    by_cases member : first ∈ uniqueTermKeys keys
    · rw [if_pos member]
      have original := (ih (key := first)).mp member
      rw [ih]
      exact ⟨fun h => List.mem_cons.mpr (Or.inr h), fun h => by
        rcases List.mem_cons.mp h with same | tail
        · exact same ▸ original
        · exact tail⟩
    · rw [if_neg member]
      simp only [List.mem_cons, ih]

theorem unique_term_keys_nodup [DecidableEq K] (keys : List K) : (uniqueTermKeys keys).Nodup := by
  induction keys with
  | nil => exact List.nodup_nil
  | cons key keys ih =>
    rw [uniqueTermKeys]
    by_cases member : key ∈ uniqueTermKeys keys
    · rw [if_pos member]; exact ih
    · rw [if_neg member]; exact List.nodup_cons.mpr ⟨member, ih⟩

def coefficientAt [DecidableEq K] (terms : List (K × Int)) (key : K) : Int :=
  (terms.map (fun term => if term.fst = key then term.snd else 0)).sum

def aggregateCoefficientTerms [DecidableEq K] (terms : List (K × Int)) : List (K × Int) :=
  ((uniqueTermKeys (terms.map Prod.fst)).map (fun key => (key, coefficientAt terms key))).filter
    (fun term => decide (term.snd ≠ 0))

theorem supported_tag_grouping_integer [DecidableEq K] (population : List X) (keys : List K)
    (nodup : keys.Nodup) (tag : X → K) (supported : ∀ x, x ∈ population → tag x ∈ keys)
    (weight : X → Int) (value : K → Int) :
    (population.map (fun x => weight x * value (tag x))).sum =
      (keys.map (fun key =>
        (population.map (fun x => if tag x = key then weight x else 0)).sum * value key)).sum := by
  have pointwise : ∀ x, x ∈ population → weight x * value (tag x) =
      (keys.map (fun key => if tag x = key then weight x * value key else 0)).sum := by
    intro x member
    have masks : (fun key => if tag x = key then weight x * value key else 0) =
        (fun key => if key = tag x then weight x * value (tag x) else 0) := by
      funext key
      by_cases same : tag x = key
      · subst key; rfl
      · rw [if_neg same, if_neg (Ne.symm same)]
    rw [masks]
    exact (sum_map_single_integer nodup (tag x) (supported x member) _).symm
  refine (congrArg List.sum (List.map_congr_left (fun x member => pointwise x member))).trans
    ((sum_map_exchange_integer population keys _).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  have factors : (fun x => if tag x = key then weight x * value key else 0) =
      (fun x => (if tag x = key then weight x else 0) * value key) := by
    funext x
    by_cases same : tag x = key <;> simp only [same, if_true, if_false, Int.zero_mul]
  rw [factors, sum_map_mul_right_integer]

theorem zero_coefficient_support_sum [DecidableEq K] (terms : List (K × Int)) (value : K → Int) :
    (((terms.filter (fun term => decide (term.snd ≠ 0))).map
      (fun term => term.snd * value term.fst))).sum =
      (terms.map (fun term => term.snd * value term.fst)).sum := by
  rw [filtered_weighted_sum_integer terms (fun term => term.snd ≠ 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  by_cases nonzero : term.snd ≠ 0
  · rw [if_pos nonzero]
  · have zero : term.snd = 0 := Classical.byContradiction nonzero
    rw [if_neg nonzero, zero, Int.zero_mul]

/-- Counter-style aggregation of equal states and removal of zero
coefficients preserve every weighted evaluation, including signed terms. -/
theorem aggregate_coefficient_terms_sum [DecidableEq K] (terms : List (K × Int)) (value : K → Int) :
    (terms.map (fun term => term.snd * value term.fst)).sum =
      ((aggregateCoefficientTerms terms).map (fun term => term.snd * value term.fst)).sum := by
  have grouped := supported_tag_grouping_integer terms (uniqueTermKeys (terms.map Prod.fst))
    (unique_term_keys_nodup _) Prod.fst
    (fun term member => (mem_unique_term_keys _).mpr (List.mem_map.mpr ⟨term, member, rfl⟩)) Prod.snd value
  refine grouped.trans ?_
  unfold aggregateCoefficientTerms
  rw [zero_coefficient_support_sum, List.map_map]
  rfl

theorem coefficient_at_indicator_sum [DecidableEq K] (terms : List (K × Int)) (key : K) :
    coefficientAt terms key =
      (terms.map (fun term => term.snd * (if term.fst = key then 1 else 0))).sum := by
  unfold coefficientAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  by_cases same : term.fst = key <;> simp only [same, if_true, if_false, Int.mul_one, Int.mul_zero]

theorem aggregate_coefficient_at [DecidableEq K] (terms : List (K × Int)) (key : K) :
    coefficientAt (aggregateCoefficientTerms terms) key = coefficientAt terms key := by
  rw [coefficient_at_indicator_sum, coefficient_at_indicator_sum]
  exact (aggregate_coefficient_terms_sum terms (fun k => if k = key then 1 else 0)).symm

theorem verified_two_unit_block_profile :
    listBlockMassKernel [1, 1] 0 = 0 ∧ listBlockMassKernel [1, 1] 1 = -2 ∧
      listBlockMassKernel [1, 1] 2 = 4 := by
  repeat rw [executable_mass_block_kernel_exact]
  simp only [compactMassBlockKernel, sorted_mass_list_total, compact_mass_block_factor_sorted]
  simp [compactMassSubsetChoices, massCounterRows, sortedMassValues, uniqueMassValues,
    sortedMassList, histogramChoiceRows, compactMassBlockFactor, AlternatingSign, Binomial, List.finRange_succ] <;> decide

theorem verified_three_unit_block_profile :
    listBlockMassKernel [1, 1, 1] 1 = 3 ∧ listBlockMassKernel [1, 1, 1] 2 = -24 ∧
      listBlockMassKernel [1, 1, 1] 3 = 36 := by
  repeat rw [executable_mass_block_kernel_exact]
  simp only [compactMassBlockKernel, sorted_mass_list_total, compact_mass_block_factor_sorted]
  simp [compactMassSubsetChoices, massCounterRows, sortedMassValues, uniqueMassValues,
    sortedMassList, histogramChoiceRows, compactMassBlockFactor, AlternatingSign, Binomial, List.finRange_succ] <;> decide

theorem verified_unequal_mass_block_profile :
    listBlockMassKernel [2, 3] 2 = -3 ∧ listBlockMassKernel [2, 3] 3 = -7 ∧
      listBlockMassKernel [2, 3] 5 = 52 := by
  repeat rw [executable_mass_block_kernel_exact]
  simp only [compactMassBlockKernel, sorted_mass_list_total, compact_mass_block_factor_sorted]
  simp [compactMassSubsetChoices, massCounterRows, sortedMassValues, uniqueMassValues,
    sortedMassList, List.mergeSort, histogramChoiceRows, compactMassBlockFactor, AlternatingSign, Binomial, List.finRange_succ] <;> decide

end ReducibleFlow.Formal

