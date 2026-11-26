module
public import OeisSourceSinkFixedNative
public import ActualLoopProfileExponents

@[expose] public section

/-! Each optional invariant diagonal is a cycle of the actual complement
of both endpoints. Neither endpoint contributes a free diagonal choice. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def oeisLoopySourceSinkFixedNative (profile : NumericCycleProfile) : Nat :=
  oeisSourceSinkFixedNative profile * 2 ^ numericCycleProfileCycleCount profile

theorem oeis_loopy_source_sink_fixed_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    oeisLoopySourceSinkFixedNative first = oeisLoopySourceSinkFixedNative second := by
  unfold oeisLoopySourceSinkFixedNative
  rw [oeis_source_sink_fixed_native_profile_invariant first second same,
    numeric_cycle_profile_cycle_count_invariant first second same]

theorem oeis_loopy_source_sink_actual_native_fixed_count (vertices : FiniteListing V)
    (h t : V) (away : t ≠ h) (labels : RootExitFixingLabelIso h t) :
    (rootedGraphInvariantListing vertices (RootedSourceSink h t) labels.val).elements.length =
      oeisLoopySourceSinkFixedNative (actualPermutationNumericProfile
        (markedComplementListing vertices (fun v => v = h ∨ v = t))
        (markedComplementPermutation labels.val (fun v => v = h ∨ v = t) (rootExitFixingMarkedPoints h t labels))) := by
  let complement := markedComplementListing vertices (fun v => v = h ∨ v = t)
  let restricted := markedComplementPermutation labels.val (fun v => v = h ∨ v = t)
    (rootExitFixingMarkedPoints h t labels)
  let profile := actualPermutationNumericProfile complement restricted
  have factor := actual_source_sink_loop_profile_factor vertices labels.val h t labels.property.1 labels.property.2
    (permutationOrbitListing complement restricted) (finiteOrbitPeriod complement restricted)
    (finite_orbit_period_positive complement restricted) (finitePermutationCycleAtlas complement restricted)
  rw [oeis_source_sink_actual_native_fixed_count vertices labels.val h t away labels.property.1 labels.property.2,
    ← actual_numeric_cycle_profile_cycle_count] at factor
  have same : (oeisSourceSinkNestedProfile vertices labels.val h t away labels.property.1 labels.property.2).multiplicity =
      profile.multiplicity := oeis_source_sink_nested_marked_inventory vertices labels away
  exact factor.trans (congrArg (fun count => count * 2 ^ numericCycleProfileCycleCount profile)
    (oeis_source_sink_fixed_native_profile_invariant _ _ same))

theorem oeis_loopy_source_sink_partition_native_fixed_count (vertices : FiniteListing V) (h t : V) (away : t ≠ h)
    (partition : CyclePartition (markedComplementListing vertices (fun v => v = h ∨ v = t)).elements.length) :
    rootExitFixingCyclePartitionFixedCount vertices h t (RootedSourceSink h t) partition =
      oeisLoopySourceSinkFixedNative (cyclePartitionNumericProfile _ partition) := by
  let cycleClass := (rootExitFixingCycleClassPartitionLabels vertices h t).backward partition
  let labels := finiteTagImageRepresentative (rootExitFixingCycleInventory vertices h t) cycleClass
  have inventory : rootExitFixingCycleInventory vertices h t labels = partition.val :=
    finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices h t) cycleClass
  exact (oeis_loopy_source_sink_actual_native_fixed_count vertices h t away labels).trans
    (oeis_loopy_source_sink_fixed_profile_invariant _ _ inventory)

end ReducibleFlow.Formal

