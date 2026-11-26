module
public import CounterAssemblyRecurrence
public import EmptyMassAssembly

@[expose] public section

namespace ReducibleFlow.Formal

/-- A terminating Counter-based assembly evaluator. The fuel is an
explicit recursion bound; all semantic results below require enough fuel. -/
def compactMassAssembliesFuel : Nat → List Nat → List (List Nat × Int)
  | 0, [] => [([], 1)]
  | 0, _ :: _ => []
  | _ + 1, [] => [([], 1)]
  | fuel + 1, head :: tail =>
    aggregateCoefficientTerms ((compactMassSubsetPairs tail).flatMap (fun choice =>
      (List.finRange (head + choice.fst.sum + 1)).flatMap (fun t =>
        (compactMassAssembliesFuel fuel choice.snd.fst).map (fun term =>
          (sortedMassList (t.val :: term.fst),
            ((choice.snd.snd : Int) * compactMassBlockKernel (sortedMassList (head :: choice.fst)) t.val) * term.snd)))))

def compactMassAssemblies (weights : List Nat) : List (List Nat × Int) :=
  compactMassAssembliesFuel weights.length weights

theorem compact_mass_assemblies_fuel_empty (fuel : Nat) :
    compactMassAssembliesFuel fuel [] = [([], 1)] := by
  cases fuel <;> rfl

theorem raw_counter_assembly_evaluation (fuel head : Nat) (tail : List Nat) (value : List Nat → Int) :
    ((compactMassAssembliesFuel (fuel + 1) (head :: tail)).map (fun term => term.snd * value term.fst)).sum =
      ((compactMassSubsetPairs tail).map (fun choice =>
        (choice.snd.snd : Int) *
          ((List.finRange (head + choice.fst.sum + 1)).map (fun t =>
            compactMassBlockKernel (sortedMassList (head :: choice.fst)) t.val *
              ((compactMassAssembliesFuel fuel choice.snd.fst).map (fun term =>
                term.snd * value (sortedMassList (t.val :: term.fst)))).sum)).sum)).sum := by
  rw [compactMassAssembliesFuel, ← aggregate_coefficient_terms_sum,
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

set_option maxHeartbeats 2000000 in
/-- Every weighted evaluation of the executable table equals the
actual unordered graph-derived assembly, with binomial multiplicities
and repeated masses handled by the proven Counter loop. -/
theorem compact_mass_assemblies_fuel_exact (fuel : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (value : List Nat → Int) :
    ((compactMassAssembliesFuel fuel weights).map (fun term => term.snd * value term.fst)).sum =
      listMassAssemblySum weights value := by
  induction fuel generalizing weights value with
  | zero =>
    have empty : weights = [] := List.length_eq_zero_iff.mp (by omega)
    subst weights
    rw [list_mass_assembly_empty]
    simp [compactMassAssembliesFuel]
  | succ fuel ih =>
    cases weights with
    | nil =>
      rw [compact_mass_assemblies_fuel_empty, list_mass_assembly_empty]
      simp
    | cons head tail =>
      rw [raw_counter_assembly_evaluation]
      let evaluation : List Nat → List Nat → Int := fun retained remainder =>
        ((List.finRange (head + retained.sum + 1)).map (fun t =>
          compactMassBlockKernel (sortedMassList (head :: retained)) t.val *
            ((compactMassAssembliesFuel fuel remainder).map (fun term =>
              term.snd * value (sortedMassList (t.val :: term.fst)))).sum)).sum
      have grouped := compact_mass_subset_pairs_sum tail evaluation
      change _ = ((compactMassSubsetPairs tail).map (fun choice =>
        (choice.snd.snd : Int) * evaluation choice.fst choice.snd.fst)).sum at grouped
      refine grouped.symm.trans ?_
      rw [list_mass_assembly_subset_recurrence]
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      unfold evaluation
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      have complementBound :
          (sortedMassList ((subtypeListing (finListing tail.length) (fun i => ¬ selected i)).elements.map
            (fun i => tail[i.val.val]'i.val.isLt))).length ≤ fuel := by
        have split := subset_and_complement_size (finListing tail.length) selected
        rw [fin_listing_length] at split
        rw [sorted_mass_list_length, List.length_map]
        simp only [List.length_cons] at enough
        omega
      rw [ih _ complementBound (fun state => value (sortedMassList (t.val :: state))),
        ← executable_mass_block_kernel_exact]

theorem executable_mass_assemblies_exact (weights : List Nat) (value : List Nat → Int) :
    ((compactMassAssemblies weights).map (fun term => term.snd * value term.fst)).sum =
      listMassAssemblySum weights value :=
  compact_mass_assemblies_fuel_exact weights.length weights (Nat.le_refl _) value

end ReducibleFlow.Formal

