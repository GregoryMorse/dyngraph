module
public import NumericCycleVectorPredicateModels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_invariant_profile_vector_sum (profile : NumericCycleProfile)
    (value : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      value firstSelected firstRemainder = value secondSelected secondRemainder) :
    ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map
      (fun selected => value
        (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
        (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected))).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector *
          value (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector))).sum := by
  let labels := cycleAtlasInvariantSelectionLabels (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
  let cycles := numericCycleProfileIndexListing profile
  let firstWeight := fun selected : InvariantPredicate (numericCycleProfilePermutation profile) =>
    value (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
      (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
  let histogramValue := fun counts : FiberSelectionVector cycles (fun index => index.fst) =>
    value (numericCycleSelectedProfile profile ((numericCycleSelectionVectorLabels profile).backward counts))
      (numericCycleRemainderProfile profile ((numericCycleSelectionVectorLabels profile).backward counts))
  have transported := weighted_sum_relabel_integer
    (invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile))
    (predicateListing cycles.elements cycles.complete) labels firstWeight (fun selected => firstWeight (labels.backward selected))
    (fun selected => congrArg firstWeight (labels.left_inverse selected).symm)
  have normalized : ((predicateListing cycles.elements cycles.complete).elements.map
      (fun selected => firstWeight (labels.backward selected))).sum =
        ((predicateListing cycles.elements cycles.complete).elements.map
          (fun selected => histogramValue (fiberSelectionVector cycles (fun index => index.fst) selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact invariant _ _ _ _ (numeric_cycle_predicate_marked_inventory profile selected)
      (numeric_cycle_predicate_unmarked_inventory profile selected)
  have grouped := subset_fiber_binomial_grouping cycles (finListing (profile.bound + 1))
    (fun index => index.fst) histogramValue
  have numeric := numeric_cycle_vector_histogram_sum profile histogramValue
    (fun vector => value (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector)) (by
      intro vector
      dsimp only [histogramValue]
      rw [(numericCycleSelectionVectorLabels profile).left_inverse vector])
  exact transported.trans (normalized.trans (grouped.trans (numeric.trans
    (numeric_cycle_vector_arithmetic_integer_sum profile (fun vector => numericCycleSelectionBinomial profile vector *
      value (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector))))))

end ReducibleFlow.Formal

