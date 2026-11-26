module
public import ElectionFunctionalSemanticBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] gamma_label_iso_finite
attribute [local instance] cycle_partition_finite

theorem election_nat_sum_cast (values : List Nat) :
    (values.sum : Int) = (values.map (fun value : Nat => (value : Int))).sum := by
  induction values with
  | nil => rfl
  | cons value values ih => simp only [List.sum_cons, List.map_cons, Int.natCast_add, ih]

theorem election_functional_burnside (n : Nat) (mode : ElectionMode) :
    populationSum (fun action : LabelIso (Fin n) (Fin n) =>
      electionPhysicalFixed mode (unrestrictedCycleProfileWord
        (actualPermutationNumericProfile (finListing n) action))) =
      ((Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)) * n.factorial : Nat) : Int) := by
  let vertices := finListing n
  have fixed : ∀ action : LabelIso (Fin n) (Fin n),
      electionPhysicalFixed mode (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices action)) =
        (electionModeNativeFixedProfileCount mode
          (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices action)) : Int) := by
    intro action
    rw [election_functional_fixed_count]
    rw [election_BOTH_MODE_NATIVE_fixed_PROFILE_count_ALL_original_graphs mode vertices action _ rfl,
      native_card_eq_nat_card]
  have original := congrArg (fun value : Nat => (value : Int))
    (election_BOTH_MODE_burnside_ENTIRE_actual_NATIVE_fixed_counts_SUM_original_plain_ORBITS mode vertices)
  rw [election_nat_sum_cast, List.map_map] at original
  rw [listing_sum (labelIsoListing vertices)]
  have terms := congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
    (fun action _ => fixed action))
  apply terms.trans
  simpa only [← listing_nat_card, native_factorial_eq, vertices, fin_listing_length,
    Nat.card_fin, Function.comp_def] using original

theorem election_functional_class_numerator (n : Nat) (mode : ElectionMode) (loops : Bool) :
    electionFunctionalNumerator mode loops n =
      ((electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int) := by
  have fixed (profile : NumericCycleProfile) :
      electionPhysicalFixed mode (unrestrictedCycleProfileWord profile) =
        (electionModeNativeFixedProfileCount mode profile : Int) := by
    rw [election_physical_fixed_native,
      election_BOTH_MODE_NATIVE_fixed_INT_IS_true_NAT_count]
  cases loops
  · have terms : electionFunctionalNumerator mode false n =
        (electionModeNativeUnlabeledNumerator mode n : Int) := by
      unfold electionFunctionalNumerator electionModeNativeUnlabeledNumerator
      rw [election_nat_sum_cast, List.map_map, listing_sum (oeisArithmeticCyclePartitionListing n)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro partition _
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one,
        Function.comp_def, Int.natCast_mul, fixed]
    rw [terms, election_BOTH_MODE_burnside_ENTIRE_native_CYCLE_CLASS_numerator_ALL_orders]
    simp only [electionPhysicalOrbitNumber, Bool.false_eq_true, ↓reduceIte,
      ← listing_nat_card, native_factorial_eq]
  · have terms : electionFunctionalNumerator mode true n =
        (electionModeOriginalLoopedNativeClassNumerator mode n : Int) := by
      unfold electionFunctionalNumerator electionModeOriginalLoopedNativeClassNumerator
      rw [election_nat_sum_cast, List.map_map, listing_sum (oeisArithmeticCyclePartitionListing n)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro partition _
      simp only [↓reduceIte, Function.comp_def, electionModeOriginalLoopedFixedProfileCount,
        Int.natCast_mul, fixed]
      ring
    rw [terms,
      election_BOTH_MODE_loops_ENTIRE_native_class_numerator_COUNTS_original_looped_GRAPH_ORBITS_times_FACTORIAL_ALL_orders]
    simp only [electionPhysicalOrbitNumber, ↓reduceIte, ← listing_nat_card, native_factorial_eq]

theorem election_functional_package : ElectionFunctionalSpecification := by
  constructor
  · intro V finite vertices action mode
    exact election_functional_fixed_count vertices action mode
  · exact election_functional_burnside
  · exact election_functional_class_numerator

/-- The some-mode primitive is exactly the unit-payload Gamma initial
state; it is not a separate strong-graph counting oracle. -/
theorem election_some_primitive_gamma (word : List Nat) (positive : ∀ d ∈ word, 0 < d) :
    electionValidPrimitive .some word = gammaNumericCensus (electionT2EqInitial word) := by
  rw [election_valid_primitive_bridge, gamma_numeric_census_bridge]
  change (electionSomeSourceWordCount word : Int) = _
  exact (election_t2_SCC_ENTIRE_actual_INITIAL_GAMMA_census_IS_independent_original_PHYSICAL_source_GRAPH_COUNT
    word positive).symm

#print axioms election_functional_package
#print axioms election_some_primitive_gamma
end ReducibleFlow.Statement
