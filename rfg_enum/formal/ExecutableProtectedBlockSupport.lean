module
public import ExecutableProtectedBlockKernel

@[expose] public section

namespace ReducibleFlow.Formal

def rawProtectedMassBlockTerms (h : Nat) (weights : List Nat) : List (Nat × Int) :=
  (compactMassSubsetChoices weights).map (fun choice =>
    (h + choice.fst.sum, (choice.snd : Int) * compactProtectedMassBlockFactor h weights.length choice.fst))

def compactProtectedMassBlockTerms (h : Nat) (weights : List Nat) : List (Nat × Int) :=
  (aggregateCoefficientTerms (rawProtectedMassBlockTerms h weights)).mergeSort
    (fun a b => decide (a.fst ≤ b.fst))

theorem raw_protected_mass_block_coefficient (h : Nat) (weights : List Nat) (t : Nat) :
    coefficientAt (rawProtectedMassBlockTerms h weights) t = compactProtectedMassBlockKernel h weights t := by
  unfold coefficientAt rawProtectedMassBlockTerms compactProtectedMassBlockKernel
  rw [List.map_map]
  simp only [sorted_mass_list_total, compact_protected_mass_block_factor_sorted]
  apply congrArg List.sum
  apply List.map_congr_left
  intro choice _
  simp only [Function.comp_apply]
  by_cases same : h + choice.fst.sum = t
  · rw [if_pos same, if_pos same]
  · rw [if_neg same, if_neg same, Int.mul_zero]

/-- Sparse aggregation preserves the full protected-root kernel, including cancellations. -/
theorem executable_protected_mass_block_support_exact (h : Nat) (weights : List Nat) (t : Nat) :
    coefficientAt (compactProtectedMassBlockTerms h weights) t = listProtectedBlockMassKernel h weights t := by
  unfold compactProtectedMassBlockTerms
  rw [coefficient_at_permutation (List.mergeSort_perm _ _), aggregate_coefficient_at,
    raw_protected_mass_block_coefficient, ← executable_protected_mass_block_kernel_exact]

theorem compact_protected_mass_block_support_nonzero (h : Nat) (weights : List Nat) (term : Nat × Int)
    (member : term ∈ compactProtectedMassBlockTerms h weights) : term.snd ≠ 0 := by
  have aggregate := (List.mergeSort_perm (aggregateCoefficientTerms (rawProtectedMassBlockTerms h weights)) _).mem_iff.mp member
  exact of_decide_eq_true (List.mem_filter.mp aggregate).2

theorem compact_protected_mass_block_support_empty (h : Nat) :
    compactProtectedMassBlockTerms h [] = [(h, 1)] := by
  simp [compactProtectedMassBlockTerms, rawProtectedMassBlockTerms, compactMassSubsetChoices,
    massCounterRows, sortedMassValues, uniqueMassValues, sortedMassList, histogramChoiceRows,
    aggregateCoefficientTerms, uniqueTermKeys, coefficientAt, compactProtectedMassBlockFactor,
    AlternatingSign]

end ReducibleFlow.Formal

