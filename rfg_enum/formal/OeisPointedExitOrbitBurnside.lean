module
public import OeisPointedExitOrbitFamilies
public import ActualExitFamilyBurnside
public import OeisPointedExitFixedNative
public import OeisRootedOrbitArithmetic

@[expose] public section

/-! Complete literal pointed-exit Burnside aggregation of genuine W/G3 values. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem oeis_pointed_exit_family_stable (vertices : FiniteListing V) (loops : Bool) (h t : V) :
    RootExitRelabelingStable h t (oeisOriginalPointedExitOrbitPredicate loops h t) := by
  cases loops with
  | false => exact root_exit_loopless_family_stable h t _ (rooted_exit_family_stable vertices h t)
  | true => exact rooted_exit_family_stable vertices h t

def oeisPointedExitOrbitNumerator (loops : Bool) (n : Nat) : Nat :=
  ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
    arithmeticCycleClassWeight (cyclePartitionNumericProfile n partition) *
      oeisPointedExitFixedWithLoops loops (cyclePartitionNumericProfile n partition))).sum

theorem oeis_pointed_exit_partition_sum_model (vertices : FiniteListing V) (loops : Bool) (h t : V) (away : t ≠ h) :
    ((rootExitFixingCyclePartitionListing vertices h t).elements.map (fun partition =>
      permutationCycleInventoryWeight (markedComplementListing vertices (fun v => v = h ∨ v = t)) partition.val *
        rootExitFixingCyclePartitionFixedCount vertices h t (oeisOriginalPointedExitOrbitPredicate loops h t) partition)).sum =
      oeisPointedExitOrbitNumerator loops (markedComplementListing vertices (fun v => v = h ∨ v = t)).elements.length := by
  apply weighted_sum_relabel (rootExitFixingCyclePartitionListing vertices h t)
    (oeisArithmeticCyclePartitionListing _) (LabelIso.identity _)
  intro partition
  rw [oeisOriginalPointedExitOrbitPredicate, oeis_pointed_exit_partition_native_fixed_count vertices loops h t away]
  exact congrArg (fun weight => weight * oeisPointedExitFixedWithLoops loops (cyclePartitionNumericProfile _ partition))
    (permutation_inventory_weight_of_profile_size _ (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition).symm)

theorem oeis_pointed_exit_orbit_numerator_exact (vertices : FiniteListing V) (loops : Bool) (h t : V) (away : t ≠ h) :
    oeisPointedExitOrbitNumerator loops (vertices.elements.length - 2) =
      (rootExitGraphFamilyOrbitListing vertices h t (oeisOriginalPointedExitOrbitPredicate loops h t)).elements.length *
        Factorial (vertices.elements.length - 2) := by
  let stable := oeis_pointed_exit_family_stable vertices loops h t
  have grouped := (root_exit_graph_cycle_class_sum vertices h t _ stable).trans
    ((root_exit_graph_cycle_partition_sum vertices h t _).trans (oeis_pointed_exit_partition_sum_model vertices loops h t away))
  rw [root_exit_fixing_cycle_partition_size vertices h t away] at grouped
  have counted := root_exit_graph_family_burnside_sum vertices h t _ stable
  rw [root_exit_fixing_label_iso_listing_factorial vertices h t away] at counted
  exact grouped.symm.trans counted

theorem oeis_pointed_exit_orbit_burnside (vertices : FiniteListing V) (loops : Bool) (h t : V) (away : t ≠ h) :
    finiteCardinality ⟨oeisUnlabeledPointedExitCfgListing vertices loops h t⟩ =
      oeisPointedExitOrbitNumerator loops (vertices.elements.length - 2) / Factorial (vertices.elements.length - 2) := by
  rw [oeis_pointed_exit_orbit_original_count]
  have counted := root_exit_graph_cycle_partition_burnside vertices h t away _
    (oeis_pointed_exit_family_stable vertices loops h t)
  rw [oeis_pointed_exit_partition_sum_model vertices loops h t away, root_exit_fixing_cycle_partition_size vertices h t away] at counted
  exact counted

end ReducibleFlow.Formal

