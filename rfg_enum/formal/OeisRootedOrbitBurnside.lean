module
public import OeisRootedOrbitArithmetic
public import GraphPartitionBurnside
public import ActualRootedFamilyBurnside
public import ActualLoopProfileExponents

@[expose] public section

/-! Every invariant literal graph count, including its diagonal choices,
is the terminating R evaluator on the actual non-entry cycle profile. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem oeis_rooted_orbit_family_stable (vertices : FiniteListing V) (loops : Bool) (h : V) :
    RootedRelabelingStable h (oeisOriginalRootedOrbitPredicate loops h) := by
  cases loops with
  | false => exact rooted_loopless_family_stable h _ (rooted_reducible_family_stable vertices h)
  | true => exact rooted_reducible_family_stable vertices h

theorem oeis_rooted_fixed_loopless_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (fun E => Loopless E ∧ RootedReducible h E) permutation).elements.length =
      (oeisRootedFixedNative (actualPermutationNumericProfile
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed))).toNat := by
  rw [oeis_rooted_fixed_native_model, ← actual_rooted_fixed_numeric_vector_count vertices permutation h fixed,
    Int.toNat_natCast]

theorem oeis_rooted_fixed_loops_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (RootedReducible h) permutation).elements.length =
      oeisRootedFixedWithLoops true (actualPermutationNumericProfile
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed)) := by
  let complement := subtypeListing vertices (fun v => v ≠ h)
  let restricted := fixedRootComplementPermutation permutation h fixed
  have factor := actual_reducible_loop_profile_factor vertices permutation h fixed
    (permutationOrbitListing complement restricted) (finiteOrbitPeriod complement restricted)
    (finite_orbit_period_positive complement restricted) (finitePermutationCycleAtlas complement restricted)
  rw [oeis_rooted_fixed_loopless_model, ← actual_numeric_cycle_profile_cycle_count] at factor
  exact factor

theorem oeis_rooted_fixed_model (vertices : FiniteListing V) (loops : Bool)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (oeisOriginalRootedOrbitPredicate loops h) permutation).elements.length =
      oeisRootedFixedWithLoops loops (actualPermutationNumericProfile
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed)) := by
  cases loops with
  | false => exact (oeis_rooted_fixed_loopless_model vertices permutation h fixed).trans (Nat.mul_one _).symm
  | true => exact oeis_rooted_fixed_loops_model vertices permutation h fixed

theorem oeis_rooted_partition_fixed_model (vertices : FiniteListing V) (loops : Bool) (h : V)
    (partition : CyclePartition (markedComplementListing vertices (fun v => v = h)).elements.length) :
    rootFixingCyclePartitionFixedCount vertices h (oeisOriginalRootedOrbitPredicate loops h) partition =
      oeisRootedFixedWithLoops loops (cyclePartitionNumericProfile _ partition) := by
  let cycleClass := (rootFixingCycleClassPartitionLabels vertices h).backward partition
  let labels := finiteTagImageRepresentative (rootFixingCycleInventory vertices h) cycleClass
  have inventory : rootFixingCycleInventory vertices h labels = partition.val :=
    (finite_tag_image_representative_tag (rootFixingCycleInventory vertices h) cycleClass)
  have profile : actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation labels.val h labels.property) = cyclePartitionNumericProfile _ partition := by
    apply oeis_numeric_cycle_profile_ext
    · rfl
    · exact inventory
  exact (oeis_rooted_fixed_model vertices loops labels.val h labels.property).trans
    (congrArg (oeisRootedFixedWithLoops loops) profile)

theorem oeis_rooted_partition_sum_model (vertices : FiniteListing V) (loops : Bool) (h : V) :
    ((rootFixingCyclePartitionListing vertices h).elements.map (fun partition =>
      permutationCycleInventoryWeight (markedComplementListing vertices (fun v => v = h)) partition.val *
        rootFixingCyclePartitionFixedCount vertices h (oeisOriginalRootedOrbitPredicate loops h) partition)).sum =
      oeisRootedOrbitNumerator loops (markedComplementListing vertices (fun v => v = h)).elements.length := by
  apply weighted_sum_relabel (rootFixingCyclePartitionListing vertices h)
    (oeisArithmeticCyclePartitionListing _) (LabelIso.identity _)
  intro partition
  rw [oeis_rooted_partition_fixed_model]
  exact congrArg (fun weight => weight * oeisRootedFixedWithLoops loops (cyclePartitionNumericProfile _ partition))
    (permutation_inventory_weight_of_profile_size _ (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition).symm)

theorem oeis_rooted_orbit_numerator_exact (vertices : FiniteListing V) (loops : Bool) (h : V) :
    oeisRootedOrbitNumerator loops (vertices.elements.length - 1) =
      (rootedGraphFamilyOrbitListing vertices h (oeisOriginalRootedOrbitPredicate loops h)).elements.length *
        Factorial (vertices.elements.length - 1) := by
  have grouped := (rooted_graph_cycle_class_sum vertices h _ (oeis_rooted_orbit_family_stable vertices loops h)).trans
    ((rooted_graph_cycle_partition_sum vertices h _).trans (oeis_rooted_partition_sum_model vertices loops h))
  rw [root_fixing_cycle_partition_size] at grouped
  have counted := rooted_graph_family_burnside_sum vertices h _ (oeis_rooted_orbit_family_stable vertices loops h)
  rw [root_fixing_label_iso_listing_factorial] at counted
  exact grouped.symm.trans counted

theorem oeis_rooted_orbit_burnside (vertices : FiniteListing V) (loops : Bool) (h : V) :
    finiteCardinality ⟨oeisUnlabeledRootedCfgListing vertices loops h⟩ =
      oeisRootedOrbitNumerator loops (vertices.elements.length - 1) / Factorial (vertices.elements.length - 1) := by
  rw [oeis_rooted_orbit_original_count]
  have counted := rooted_graph_cycle_partition_burnside vertices h _ (oeis_rooted_orbit_family_stable vertices loops h)
  rw [oeis_rooted_partition_sum_model, root_fixing_cycle_partition_size] at counted
  exact counted

theorem oeis_rooted_orbit_divisibility (vertices : FiniteListing V) (loops : Bool) (h : V) :
    Factorial (vertices.elements.length - 1) ∣ oeisRootedOrbitNumerator loops (vertices.elements.length - 1) :=
  ⟨(rootedGraphFamilyOrbitListing vertices h (oeisOriginalRootedOrbitPredicate loops h)).elements.length,
    (oeis_rooted_orbit_numerator_exact vertices loops h).trans (Nat.mul_comm _ _)⟩

end ReducibleFlow.Formal

