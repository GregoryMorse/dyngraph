module
public import TwoProtectedListAssembly
public import ExecutableSingleProtectedAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def compactTwoProtectedMassAssemblies (a b : Nat) (weights : List Nat) :
    List ((Nat × Nat × List Nat) × Int) :=
  aggregateCoefficientTerms ((compactMassSubsetPairs weights).flatMap (fun choice =>
    (List.finRange (a + choice.fst.sum + 1)).flatMap (fun t =>
      (compactSingleProtectedMassAssemblies b choice.snd.fst).map (fun term =>
        ((t.val, term.fst),
          ((choice.snd.snd : Int) * compactProtectedMassBlockKernel a choice.fst t.val) * term.snd)))))

theorem raw_two_protected_assembly_evaluation (a b : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) :
    ((compactTwoProtectedMassAssemblies a b weights).map
      (fun term => term.snd * value term.fst.fst term.fst.snd.fst term.fst.snd.snd)).sum =
      ((compactMassSubsetPairs weights).map (fun choice => (choice.snd.snd : Int) *
        ((List.finRange (a + choice.fst.sum + 1)).map (fun t =>
          compactProtectedMassBlockKernel a choice.fst t.val *
            ((compactSingleProtectedMassAssemblies b choice.snd.fst).map
              (fun term => term.snd * value t.val term.fst.fst term.fst.snd)).sum)).sum)).sum := by
  rw [compactTwoProtectedMassAssemblies,
    ← aggregate_coefficient_terms_sum _ (fun state : Nat × Nat × List Nat => value state.fst state.snd.fst state.snd.snd),
    flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro choice _
  rw [flat_map_weight_sum_integer, ← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [List.map_map, ← sum_map_mul_left_integer, ← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  simp only [Function.comp_apply]
  rw [Int.mul_assoc, Int.mul_assoc]

/-- The complete two-mark Counter assembly is equal to the actual separated-partition
assembly, with repeated masses and both protected kernels fully accounted for. -/
theorem executable_two_protected_mass_assemblies_exact (a b : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) :
    ((compactTwoProtectedMassAssemblies a b weights).map
      (fun term => term.snd * value term.fst.fst term.fst.snd.fst term.fst.snd.snd)).sum =
      listTwoProtectedMassAssemblySum a b weights value := by
  classical
  rw [raw_two_protected_assembly_evaluation]
  let evaluation : List Nat → List Nat → Int := fun retained remainder =>
    ((List.finRange (a + retained.sum + 1)).map (fun t =>
      compactProtectedMassBlockKernel a retained t.val *
        ((compactSingleProtectedMassAssemblies b remainder).map
          (fun term => term.snd * value t.val term.fst.fst term.fst.snd)).sum)).sum
  have grouped := compact_mass_subset_pairs_sum weights evaluation
  change _ = ((compactMassSubsetPairs weights).map (fun choice =>
    (choice.snd.snd : Int) * evaluation choice.fst choice.snd.fst)).sum at grouped
  refine grouped.symm.trans ?_
  rw [list_two_protected_mass_assembly_subset_recurrence]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  unfold evaluation
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [executable_single_protected_mass_assemblies_exact, ← executable_protected_mass_block_kernel_exact]

def compactCanonicalTwoProtectedMassAssemblies (a b : Nat) (weights : List Nat) :
    List (TwoHeaderKernelState × Int) :=
  aggregateCoefficientTerms ((compactTwoProtectedMassAssemblies a b weights).map (fun term =>
    (canonicalTwoHeaderKernelState term.fst.fst term.fst.snd.fst term.fst.snd.snd, term.snd)))

theorem executable_canonical_two_protected_assemblies_exact (a b : Nat) (weights : List Nat)
    (value : TwoHeaderKernelState → Int) :
    ((compactCanonicalTwoProtectedMassAssemblies a b weights).map (fun term => term.snd * value term.fst)).sum =
      listTwoProtectedMassAssemblySum a b weights (fun first second ordinary =>
        value (canonicalTwoHeaderKernelState first second ordinary)) := by
  unfold compactCanonicalTwoProtectedMassAssemblies
  rw [← aggregate_coefficient_terms_sum, List.map_map]
  exact executable_two_protected_mass_assemblies_exact a b weights
    (fun first second ordinary => value (canonicalTwoHeaderKernelState first second ordinary))

theorem compact_canonical_two_protected_assembly_nonzero (a b : Nat) (weights : List Nat)
    (term : TwoHeaderKernelState × Int)
    (member : term ∈ compactCanonicalTwoProtectedMassAssemblies a b weights) : term.snd ≠ 0 :=
  of_decide_eq_true (List.mem_filter.mp member).2

end ReducibleFlow.Formal

