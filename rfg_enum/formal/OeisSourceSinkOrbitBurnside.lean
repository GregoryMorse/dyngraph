module
public import OeisSourceSinkOrbitFamilies
public import OeisSourceSinkFixedNative
public import OeisRootedOrbitArithmetic

@[expose] public section

/-! Complete literal source-sink Burnside aggregation of genuine G2 values. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def oeisSourceSinkOrbitNumerator (n : Nat) : Nat :=
  ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
    arithmeticCycleClassWeight (cyclePartitionNumericProfile n partition) *
      oeisSourceSinkFixedNative (cyclePartitionNumericProfile n partition))).sum

theorem oeis_source_sink_partition_sum_model (vertices : FiniteListing V) (h t : V) (away : t ≠ h) :
    ((rootExitFixingCyclePartitionListing vertices h t).elements.map (fun partition =>
      permutationCycleInventoryWeight (markedComplementListing vertices (fun v => v = h ∨ v = t)) partition.val *
        rootExitFixingCyclePartitionFixedCount vertices h t (fun E => Loopless E ∧ RootedSourceSink h t E) partition)).sum =
      oeisSourceSinkOrbitNumerator (markedComplementListing vertices (fun v => v = h ∨ v = t)).elements.length := by
  apply weighted_sum_relabel (rootExitFixingCyclePartitionListing vertices h t)
    (oeisArithmeticCyclePartitionListing _) (LabelIso.identity _)
  intro partition
  rw [oeis_source_sink_partition_native_fixed_count vertices h t away]
  exact congrArg (fun weight => weight * oeisSourceSinkFixedNative (cyclePartitionNumericProfile _ partition))
    (permutation_inventory_weight_of_profile_size _ (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition).symm)

theorem oeis_source_sink_orbit_numerator_exact (vertices : FiniteListing V) (h t : V) (away : t ≠ h) :
    oeisSourceSinkOrbitNumerator (vertices.elements.length - 2) =
      (rootExitGraphFamilyOrbitListing vertices h t (fun E => Loopless E ∧ RootedSourceSink h t E)).elements.length *
        Factorial (vertices.elements.length - 2) := by
  let stable := root_exit_loopless_family_stable h t _ (rooted_source_sink_family_stable vertices h t)
  have grouped := (root_exit_graph_cycle_class_sum vertices h t _ stable).trans
    ((root_exit_graph_cycle_partition_sum vertices h t _).trans (oeis_source_sink_partition_sum_model vertices h t away))
  rw [root_exit_fixing_cycle_partition_size vertices h t away] at grouped
  have counted := root_exit_graph_family_burnside_sum vertices h t _ stable
  rw [root_exit_fixing_label_iso_listing_factorial vertices h t away] at counted
  exact grouped.symm.trans counted

theorem oeis_source_sink_orbit_burnside (vertices : FiniteListing V) (h t : V) (away : t ≠ h) :
    finiteCardinality ⟨oeisUnlabeledSourceSinkCfgListing vertices h t⟩ =
      oeisSourceSinkOrbitNumerator (vertices.elements.length - 2) / Factorial (vertices.elements.length - 2) := by
  rw [oeis_source_sink_orbit_original_count]
  have counted := root_exit_graph_cycle_partition_burnside vertices h t away _
    (root_exit_loopless_family_stable h t _ (rooted_source_sink_family_stable vertices h t))
  rw [oeis_source_sink_partition_sum_model vertices h t away, root_exit_fixing_cycle_partition_size vertices h t away] at counted
  exact counted

end ReducibleFlow.Formal

