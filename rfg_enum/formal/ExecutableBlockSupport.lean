module
public import CounterRemainders

@[expose] public section

namespace ReducibleFlow.Formal

def rawMassBlockTerms (weights : List Nat) : List (Nat × Int) :=
  (compactMassSubsetChoices weights).map (fun choice =>
    (choice.fst.sum, (choice.snd : Int) * compactMassBlockFactor weights.length choice.fst))

def compactMassBlockTerms (weights : List Nat) : List (Nat × Int) :=
  (aggregateCoefficientTerms (rawMassBlockTerms weights)).mergeSort
    (fun a b => decide (a.fst ≤ b.fst))

theorem coefficient_at_permutation {K : Type} [DecidableEq K] {first second : List (K × Int)}
    (perm : first.Perm second) (key : K) : coefficientAt first key = coefficientAt second key :=
  permutation_sum_integer (perm.map (fun term => if term.fst = key then term.snd else 0))

theorem raw_mass_block_coefficient (weights : List Nat) (t : Nat) :
    coefficientAt (rawMassBlockTerms weights) t = compactMassBlockKernel weights t := by
  unfold coefficientAt rawMassBlockTerms compactMassBlockKernel
  rw [List.map_map]
  simp only [sorted_mass_list_total, compact_mass_block_factor_sorted]
  apply congrArg List.sum
  apply List.map_congr_left
  intro choice _
  simp only [Function.comp_apply]
  by_cases same : choice.fst.sum = t
  · rw [if_pos same, if_pos same]
  · rw [if_neg same, if_neg same, Int.mul_zero]

/-- The full sparse, zero-trimmed executable block table has exactly
the graph-derived coefficient at every mass, including cancellations. -/
theorem executable_mass_block_support_exact (weights : List Nat) (t : Nat) :
    coefficientAt (compactMassBlockTerms weights) t = listBlockMassKernel weights t := by
  unfold compactMassBlockTerms
  rw [coefficient_at_permutation (List.mergeSort_perm _ _), aggregate_coefficient_at,
    raw_mass_block_coefficient, ← executable_mass_block_kernel_exact]

theorem compact_mass_block_support_nonzero (weights : List Nat) (term : Nat × Int)
    (member : term ∈ compactMassBlockTerms weights) : term.snd ≠ 0 := by
  have aggregate := (List.mergeSort_perm (aggregateCoefficientTerms (rawMassBlockTerms weights)) _).mem_iff.mp member
  exact of_decide_eq_true (List.mem_filter.mp aggregate).2

theorem compact_mass_block_support_singleton (w : Nat) : compactMassBlockTerms [w] = [(w, 1)] := by
  by_cases zero : w = 0
  · subst w
    simp [compactMassBlockTerms, rawMassBlockTerms, compactMassSubsetChoices, massCounterRows,
      sortedMassValues, uniqueMassValues, sortedMassList, histogramChoiceRows, List.finRange_succ,
      aggregateCoefficientTerms, uniqueTermKeys, coefficientAt, compactMassBlockFactor, AlternatingSign, Binomial]
  · simp [compactMassBlockTerms, rawMassBlockTerms, compactMassSubsetChoices, massCounterRows,
    sortedMassValues, uniqueMassValues, sortedMassList, histogramChoiceRows, List.finRange_succ,
    aggregateCoefficientTerms, uniqueTermKeys, coefficientAt, compactMassBlockFactor, AlternatingSign, Binomial,
    zero, Ne.symm zero]

end ReducibleFlow.Formal

