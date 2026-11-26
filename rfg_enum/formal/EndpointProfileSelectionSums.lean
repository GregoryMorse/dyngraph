module
public import EndpointFourProfileWeights

@[expose] public section

/-! Whole binomial profile-selection sums. Complete cycle-subset populations
supply each coefficient; all bound/cycle-name invariance premises are proved
for the actual endpoint weight, rather than assumed by a certificate. -/
namespace ReducibleFlow.Formal

noncomputable def endpointProfileSelectionSum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum

theorem endpoint_actual_selection_profile_sum {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity → firstRemainder.multiplicity = secondRemainder.multiplicity →
      weight firstSelected firstRemainder = weight secondSelected secondRemainder) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      weight (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected))).sum =
      endpointProfileSelectionSum (actualPermutationNumericProfile vertices permutation) weight :=
  actual_invariant_selection_numeric_profile_sum vertices permutation weight invariant

theorem endpoint_profile_selection_sum_compare (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity)
    (firstWeight secondWeight : NumericCycleProfile → NumericCycleProfile → Int)
    (firstInvariant : ∀ a b c d, a.multiplicity = b.multiplicity → c.multiplicity = d.multiplicity → firstWeight a c = firstWeight b d)
    (secondInvariant : ∀ a b c d, a.multiplicity = b.multiplicity → c.multiplicity = d.multiplicity → secondWeight a c = secondWeight b d)
    (comparison : ∀ a b c d, a.multiplicity = b.multiplicity → c.multiplicity = d.multiplicity → firstWeight a c = secondWeight b d) :
    endpointProfileSelectionSum first firstWeight = endpointProfileSelectionSum second secondWeight := by
  let source := numericCycleProfileVertexListing first
  let target := numericCycleProfileVertexListing second
  let before := numericCycleProfilePermutation first
  let after := numericCycleProfilePermutation second
  let inventory := (numeric_cycle_profile_permutation_inventory first).trans
    (same.trans (numeric_cycle_profile_permutation_inventory second).symm)
  let labels := actualCycleInventoryConjugacy source target before after inventory
  let commutes := actual_cycle_inventory_conjugacy_commutes source target before after inventory
  let marks := invariantPredicateRelabelLabels labels before after commutes
  have moved := weighted_sum_relabel_integer (invariantPredicateListing source before) (invariantPredicateListing target after) marks
    (fun selected => firstWeight (actualMarkedNumericProfile source before selected) (actualUnmarkedNumericProfile source before selected))
    (fun selected => secondWeight (actualMarkedNumericProfile target after selected) (actualUnmarkedNumericProfile target after selected)) (by
      intro selected
      have compatible : ∀ v, selected.val v ↔ (marks.forward selected).val (labels.forward v) := by
        intro v
        change selected.val v ↔ selected.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact comparison _ _ _ _
        (actual_marked_numeric_profile_relabel source target labels before after commutes selected (marks.forward selected) compatible)
        (actual_unmarked_numeric_profile_relabel source target labels before after commutes selected (marks.forward selected) compatible))
  exact (numeric_invariant_selection_profile_sum first firstWeight firstInvariant).symm.trans
    (moved.trans (numeric_invariant_selection_profile_sum second secondWeight secondInvariant))

noncomputable def endpointSinkProfileSelectionSum (loops : Bool) (isolated source rest : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum rest (fun sink middle => endpointFourProfileWeight loops isolated source sink middle)

theorem endpoint_sink_profile_selection_inventory_invariant (loops : Bool)
    (firstIsolated secondIsolated firstSource secondSource firstRest secondRest : NumericCycleProfile)
    (isolatedSame : firstIsolated.multiplicity = secondIsolated.multiplicity)
    (sourceSame : firstSource.multiplicity = secondSource.multiplicity)
    (restSame : firstRest.multiplicity = secondRest.multiplicity) :
    endpointSinkProfileSelectionSum loops firstIsolated firstSource firstRest =
      endpointSinkProfileSelectionSum loops secondIsolated secondSource secondRest :=
  endpoint_profile_selection_sum_compare firstRest secondRest restSame _ _
    (fun a b c d ab cd => endpoint_four_profile_weight_inventory_invariant loops firstIsolated firstIsolated firstSource firstSource a b c d rfl rfl ab cd)
    (fun a b c d ab cd => endpoint_four_profile_weight_inventory_invariant loops secondIsolated secondIsolated secondSource secondSource a b c d rfl rfl ab cd)
    (fun a b c d ab cd => endpoint_four_profile_weight_inventory_invariant loops firstIsolated secondIsolated firstSource secondSource a b c d isolatedSame sourceSame ab cd)

noncomputable def endpointSourceProfileSelectionSum (loops : Bool) (isolated rest : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum rest (fun source remainder => endpointSinkProfileSelectionSum loops isolated source remainder)

theorem endpoint_source_profile_selection_inventory_invariant (loops : Bool)
    (firstIsolated secondIsolated firstRest secondRest : NumericCycleProfile)
    (isolatedSame : firstIsolated.multiplicity = secondIsolated.multiplicity)
    (restSame : firstRest.multiplicity = secondRest.multiplicity) :
    endpointSourceProfileSelectionSum loops firstIsolated firstRest = endpointSourceProfileSelectionSum loops secondIsolated secondRest :=
  endpoint_profile_selection_sum_compare firstRest secondRest restSame _ _
    (fun a b c d ab cd => endpoint_sink_profile_selection_inventory_invariant loops firstIsolated firstIsolated a b c d rfl ab cd)
    (fun a b c d ab cd => endpoint_sink_profile_selection_inventory_invariant loops secondIsolated secondIsolated a b c d rfl ab cd)
    (fun a b c d ab cd => endpoint_sink_profile_selection_inventory_invariant loops firstIsolated secondIsolated a b c d isolatedSame ab cd)

noncomputable def endpointFourRegionProfileSelectionSum (loops : Bool) (whole : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum whole (fun isolated rest => endpointSourceProfileSelectionSum loops isolated rest)

theorem endpoint_four_region_selection_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    endpointFourRegionProfileSelectionSum loops first = endpointFourRegionProfileSelectionSum loops second :=
  endpoint_profile_selection_sum_compare first second same _ _
    (fun a b c d ab cd => endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)
    (fun a b c d ab cd => endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)
    (fun a b c d ab cd => endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)

end ReducibleFlow.Formal

