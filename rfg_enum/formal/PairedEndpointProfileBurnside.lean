module
public import PairedEndpointBurnsideCounts

@[expose] public section

/-! ENTIRE original endpoint literal profile formula summed over EVERY
permutation class is the whole Burnside numerator, with exact integer trace. -/
namespace ReducibleFlow.Formal
variable {V : Type}

noncomputable def pairedEndpointClassProfileSeries (loops : Bool) : GgfProfileSeries :=
  endpointClassProfileSeries (endpointDoublyPointedProfileFormula loops)

theorem paired_endpoint_complete_profile_burnside_sum (vertices : FiniteListing V) (loops : Bool) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => pairedEndpointClassProfileSeries loops vertices.elements.length partition)).sum =
      (pairedEndpointBurnsideNumerator vertices loops : Int) := by
  classical
  let weight := fun permutation : LabelIso V V =>
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows : ∀ partition : CyclePartition vertices.elements.length,
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      pairedEndpointClassProfileSeries loops vertices.elements.length partition := by
    intro partition
    have formula := endpoint_entire_doubly_pointed_profile_class_formula vertices loops
      (cyclePartitionNumericProfile vertices.elements.length partition) (by rw [cycle_partition_numeric_profile_weight])
    change ((subtypeListing (labelIsoListing vertices)
      (fun permutation => PermutationOrbitInventory vertices permutation = partition.val)).elements.map
        (fun permutation => weight permutation.val)).sum =
          pairedEndpointClassProfileSeries loops vertices.elements.length partition at formula
    rw [weighted_subtype_sum_integer
      (labelIsoListing vertices) (fun permutation => PermutationOrbitInventory vertices permutation = partition.val)
      weight] at formula
    refine (congrArg List.sum (List.map_congr_left (fun permutation _ => ?_))).trans formula
    have guard : actualCyclePartition vertices permutation = partition ↔ PermutationOrbitInventory vertices permutation = partition.val :=
      ⟨congrArg Subtype.val, fun same => Subtype.ext same⟩
    by_cases same : PermutationOrbitInventory vertices permutation = partition.val
    · rw [ite_eq_left same, ite_eq_left (guard.mpr same)]
    · rw [ite_eq_right same, ite_eq_right (fun hit => same (guard.mp hit))]
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

theorem paired_endpoint_entire_profile_table_burnside_numerator (vertices : FiniteListing V) (loops : Bool) :
    ciSourceRowTotal (ggfProfileTable (pairedEndpointClassProfileSeries loops) vertices.elements.length) =
      (pairedEndpointBurnsideNumerator vertices loops : Int) := by
  unfold ciSourceRowTotal ggfProfileTable
  simp only [List.map_map, Function.comp_def]
  exact paired_endpoint_complete_profile_burnside_sum vertices loops

theorem paired_endpoint_entire_literal_formula_fraction_count (vertices : FiniteListing V) (loops : Bool) :
    endpointOrdinaryContentTrace (endpointDoublyPointedProfileFormula loops) vertices.elements.length =
      (pairedEndpointOrbitCount vertices loops : Int) := by
  unfold endpointOrdinaryContentTrace
  change mkRat (ciSourceRowTotal (ggfProfileTable (pairedEndpointClassProfileSeries loops) vertices.elements.length))
    (Factorial vertices.elements.length) = (pairedEndpointOrbitCount vertices loops : Int)
  rw [paired_endpoint_entire_profile_table_burnside_numerator vertices loops]
  exact paired_endpoint_whole_fraction_orbit_count vertices loops

theorem paired_endpoint_entire_literal_formula_integral (loops : Bool) (n : Nat) :
    (endpointOrdinaryContentTrace (endpointDoublyPointedProfileFormula loops) n).den = 1 := by
  have counted := paired_endpoint_entire_literal_formula_fraction_count (finListing n) loops
  rw [fin_listing_length] at counted
  rw [counted, Rat.den_intCast]

end ReducibleFlow.Formal

