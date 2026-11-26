module
public import InvariantPredicateComplementSummation
public import NumericPointedCoReachVectorRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

noncomputable def numericRootedExitFixedCount (profile : NumericCycleProfile) : Int :=
  (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) +
    ((numericCycleSelectionVectorListing profile).elements.map (fun outside =>
      numericCycleSelectionBinomial profile outside *
        numericRootedExitFixedProfileTerm (numericCycleRemainderProfile profile outside)
          (numericRootPoolProfile (numericCycleSelectedProfile profile outside)))).sum

/-- The vector indexes the undistinguished cycles outside the root region.
Its complement indexes the root region. The exit is not included in the
binomial choices; it is the extra singleton in the outside F profile. -/
theorem actual_rooted_exit_numeric_fixed_count {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V)
    (fixedExit : permutation.forward exit = exit) (distinct : exit ≠ h) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      numericRootedExitFixedCount
        (actualPermutationNumericProfile
          (subtypeListing (subtypeListing vertices (fun v => v ≠ h)) (fun v => v ≠ (⟨exit, distinct⟩ : RootComplement h)))
          (fixedRootComplementPermutation (fixedRootComplementPermutation permutation h fixed)
            (⟨exit, distinct⟩ : RootComplement h) (Subtype.ext fixedExit))) := by
  let others := subtypeListing vertices (fun v => v ≠ h)
  let phi := fixedRootComplementPermutation permutation h fixed
  let endpoint : RootComplement h := ⟨exit, distinct⟩
  have endpointFixed : phi.forward endpoint = endpoint := Subtype.ext fixedExit
  let middle := subtypeListing others (fun v => v ≠ endpoint)
  let psi := fixedRootComplementPermutation phi endpoint endpointFixed
  let profile := actualPermutationNumericProfile middle psi
  let weight := fun outside root => numericRootedExitFixedProfileTerm root outside
  have invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      weight firstSelected firstRemainder = weight secondSelected secondRemainder := by
    intro firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder
    exact numeric_rooted_exit_fixed_profile_term_invariant _ _ _ _ sameRemainder sameSelected
  have vectors := actual_pointed_support_profile_vector_sum others phi endpoint endpointFixed profile rfl weight invariant
  have complements := invariant_rooted_exit_complement_weight_sum others phi endpoint
  have actual := actual_rooted_exit_fixed_selection_numeric_sum vertices permutation h fixed exit fixedExit distinct
  change _ = (numericFixedHeaderTable (actualPermutationNumericProfile others phi) : Int) +
    ((invariantPredicateListing others phi).elements.map (fun selected =>
      if ¬ selected.val endpoint then numericRootedExitFixedProfileTerm
        (actualMarkedNumericProfile others phi selected) (actualUnmarkedNumericProfile others phi selected) else 0)).sum at actual
  have same : (actualPermutationNumericProfile others phi).multiplicity =
      (numericRootPoolProfile profile).multiplicity := fixed_exit_full_numeric_profile others phi endpoint endpointFixed
  rw [numeric_fixed_header_table_profile_invariant _ _ same, complements] at actual
  exact actual.trans (congrArg (fun n : Int => (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) + n) vectors)

end ReducibleFlow.Formal

