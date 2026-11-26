module
public import ProtectedAnchorListStates
public import ExecutableProtectedBlockSupport
public import ExecutableMassAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def compactSingleProtectedMassAssemblies (h : Nat) (weights : List Nat) : List ((Nat × List Nat) × Int) :=
  aggregateCoefficientTerms ((compactMassSubsetPairs weights).flatMap (fun choice =>
    (List.finRange (h + choice.fst.sum + 1)).flatMap (fun t =>
      (compactMassAssemblies choice.snd.fst).map (fun term =>
        ((t.val, term.fst),
          ((choice.snd.snd : Int) * compactProtectedMassBlockKernel h choice.fst t.val) * term.snd)))))

theorem raw_single_protected_assembly_evaluation (h : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) :
    ((compactSingleProtectedMassAssemblies h weights).map (fun term => term.snd * value term.fst.fst term.fst.snd)).sum =
      ((compactMassSubsetPairs weights).map (fun choice => (choice.snd.snd : Int) *
        ((List.finRange (h + choice.fst.sum + 1)).map (fun t =>
          compactProtectedMassBlockKernel h choice.fst t.val *
            ((compactMassAssemblies choice.snd.fst).map (fun term => term.snd * value t.val term.fst)).sum)).sum)).sum := by
  rw [compactSingleProtectedMassAssemblies,
    ← aggregate_coefficient_terms_sum _ (fun state : Nat × List Nat => value state.fst state.snd),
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

/-- The finite Counter evaluator is equal to the marked-block partition assembly for every
weighted output evaluation, not only for coefficient indicators or selected test states. -/
theorem executable_single_protected_mass_assemblies_exact (h : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) :
    ((compactSingleProtectedMassAssemblies h weights).map (fun term => term.snd * value term.fst.fst term.fst.snd)).sum =
      listSingleProtectedMassAssemblySum h weights value := by
  classical
  rw [raw_single_protected_assembly_evaluation]
  let evaluation : List Nat → List Nat → Int := fun retained remainder =>
    ((List.finRange (h + retained.sum + 1)).map (fun t =>
      compactProtectedMassBlockKernel h retained t.val *
        ((compactMassAssemblies remainder).map (fun term => term.snd * value t.val term.fst)).sum)).sum
  have grouped := compact_mass_subset_pairs_sum weights evaluation
  change _ = ((compactMassSubsetPairs weights).map (fun choice =>
    (choice.snd.snd : Int) * evaluation choice.fst choice.snd.fst)).sum at grouped
  refine grouped.symm.trans ?_
  rw [list_single_protected_mass_assembly_subset_recurrence]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  unfold evaluation
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [executable_mass_assemblies_exact, ← executable_protected_mass_block_kernel_exact]

theorem compact_single_protected_assembly_nonzero (h : Nat) (weights : List Nat)
    (term : (Nat × List Nat) × Int) (member : term ∈ compactSingleProtectedMassAssemblies h weights) :
    term.snd ≠ 0 :=
  of_decide_eq_true (List.mem_filter.mp member).2

end ReducibleFlow.Formal

