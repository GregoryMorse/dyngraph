module
public import PartitionSetModels
public import NetworkMarkedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem partition_set_whole_native {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition action)
    (family : ElectionSPBranchSpineSection exchange partition) :
    electionSPBranchSectionFiniteNative vertices partition family =
      partitionSetState generatedNetworkAlgebra vertices exchange partition
        (fun orbit => electionSPActualReturnGraphFiniteNative vertices exchange partition orbit
          ((electionSPBranchWholeActualReturnLabels vertices exchange partition).forward family orbit)) := by
  let frame : ElectionSPFixedProfileFrame action exchange :=
    ⟨partition, false, false, by split <;> rfl, by split <;> rfl⟩
  let codes := fun orbit => electionSPActualReturnGraphFiniteNative vertices exchange partition orbit
    ((electionSPBranchWholeActualReturnLabels vertices exchange partition).forward family orbit)
  have native := (election_sp_monodromy_ENTIRE_WHOLE_return_SOURCE_native vertices action exchange frame family).symm.trans
    (election_sp_orbit_weight_ENTIRE_WHOLE_actual_return_native vertices action exchange frame
      ((electionSPBranchWholeActualReturnLabels vertices exchange partition).forward family))
  have left : electionSPFixedFrameSectionNative vertices ⟨frame, family⟩ =
      (electionSPBranchSectionFiniteNative vertices partition family).val := by
    change electionOriginalExecutablePoleClosureMap false false _ = _
    rw [← election_sp_anchor_inventory_ENTIRE_section_native]
    exact election_rmt_adjacent_ENTIRE_false_closure_generated_identity _
  have right : electionSPFiniteReturnFrameNative vertices frame codes =
      (partitionSetState generatedNetworkAlgebra vertices exchange partition codes).val := by
    rw [← network_frame_state_native]
    change electionOriginalExecutablePoleClosureMap false false _ = _
    exact election_rmt_adjacent_ENTIRE_false_closure_generated_identity _
  exact Subtype.ext (left.symm.trans (native.trans right))

theorem partition_set_coefficient_native {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition action)
    (target : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange partition)
      (fun family => electionSPBranchSectionFiniteNative vertices partition family = target)⟩ =
      partitionSetCoefficient generatedNetworkAlgebra
        (fun profile mode state => electionSPNumericSeriesEvaluator profile mode state.val)
        vertices exchange partition target := by
  letI := network_state_finite generatedNetworkAlgebra
  letI := network_branch_orbits_finite vertices partition
  let indices := equivariantPartitionBlockOrbitListing vertices partition
  let fibers := electionSPActualOrbitReturnGraphListing vertices exchange partition
  let observe := fun orbit graph => electionSPActualReturnGraphFiniteNative vertices exchange partition orbit graph
  let gate := fun codes => partitionSetState generatedNetworkAlgebra vertices exchange partition codes = target
  let source := fun family : ElectionSPBranchSpineSection exchange partition =>
    electionSPBranchSectionFiniteNative vertices partition family = target
  let destination := fun returns : ∀ orbit : ElectionSPBranchBlockOrbit partition,
      ElectionSPActualOrbitReturnGraph vertices exchange partition orbit => gate (fun orbit => observe orbit (returns orbit))
  let whole := electionSPBranchWholeActualReturnLabels vertices exchange partition
  let labels := restrictedLabelIso whole source destination (by
    intro family
    exact congrArg (fun result => result = target) (partition_set_whole_native vertices exchange partition family) |>.to_iff)
  have moved := cardinality_bijection
    ⟨subtypeListing (electionSPBranchSpineSectionListing vertices exchange partition) source⟩
    ⟨subtypeListing (generalPiListing indices fibers) destination⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have product := election_sp_monodromy_ENTIRE_independent_inventory_PRODUCT indices fibers
    electionSPFiniteGeneratedStateListing observe gate
  refine moved.trans (product.trans ?_)
  unfold partitionSetCoefficient
  rw [listing_sum (subtypeListing (generalPiListing indices
    (fun _ => electionSPFiniteGeneratedStateListing)) gate)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  rw [listing_product indices]
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  rw [election_rmt_marked_SET_ENTIRE_actual_return_native_count_IS_numeric_S,
    network_pole_parity_bridge]
  rfl

theorem partition_set_operator_native (profile : NumericCycleProfile) (exchange : Bool)
    (target : ElectionSPFiniteNetworkState) :
    partitionSetOperator generatedNetworkAlgebra
      (fun next mode state => electionSPNumericSeriesEvaluator next mode state.val) profile exchange target =
      electionSPActualNumericSetGetter profile exchange target := by
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  letI := network_partitions_finite vertices action
  let parts := equivariantSetPartitionListing vertices action
  let each := fun partition : EquivariantSetPartition action =>
    subtypeListing (electionSPBranchSpineSectionListing vertices exchange partition)
    (fun family => electionSPBranchSectionFiniteNative vertices partition family = target)
  let labels : LabelIso
      {data : ElectionSPBranchSetData action exchange // electionSPBranchSetFiniteNative vertices data = target}
      (Sigma fun partition : EquivariantSetPartition action =>
        {family : ElectionSPBranchSpineSection exchange partition //
          electionSPBranchSectionFiniteNative vertices partition family = target}) :=
    ⟨fun data => ⟨data.val.fst, ⟨data.val.snd, data.property⟩⟩,
      fun data => ⟨⟨data.fst, data.snd.val⟩, data.snd.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have moved := cardinality_bijection
    ⟨electionSPBranchNativeInventoryListing vertices action exchange target⟩
    ⟨sigmaListing parts each⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have grouped := cardinality_sigma parts (fun partition => ⟨each partition⟩) ⟨sigmaListing parts each⟩
  unfold partitionSetOperator
  refine (listing_sum parts _).trans ?_
  refine Eq.trans ?_ (moved.trans grouped).symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact (partition_set_coefficient_native vertices exchange partition target).symm

theorem partition_set_return_bounded {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} (partition : EquivariantSetPartition action)
    (orbit : ElectionSPBranchBlockOrbit partition) :
    numericCycleProfileWeight (actualPermutationNumericProfile
      (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
      (electionSPBranchOrbitReturn vertices partition orbit)) ≤ vertices.elements.length := by
  rw [actual_permutation_numeric_profile_weight]
  unfold partitionBlockListing
  rw [selection_size_listing]
  exact selection_size_bound _ _

theorem partition_set_coefficient_congr (machine : NetworkRecognizer) (first last : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) {action : LabelIso U U} (exchange : Bool)
    (partition : EquivariantSetPartition action) (target : machine.State)
    (same : ∀ next mode state, numericCycleProfileWeight next ≤ vertices.elements.length →
      first next mode state = last next mode state) :
    partitionSetCoefficient machine first vertices exchange partition target =
      partitionSetCoefficient machine last vertices exchange partition target := by
  letI := network_state_finite machine
  letI := network_branch_orbits_finite vertices partition
  unfold partitionSetCoefficient
  apply congrArg populationSum
  funext codes
  apply congrArg populationProduct
  funext orbit
  exact same _ _ _ (partition_set_return_bounded vertices partition orbit)

theorem partition_set_guarded_physical (profile : NumericCycleProfile) (exchange : Bool)
    (target : ElectionSPFiniteNetworkState) :
    partitionGuardedSet generatedNetworkAlgebra profile
      (fun next _ mode state => electionSPActualNumericSeriesGetter next mode state.val) exchange target =
      electionSPActualNumericSetGetter profile exchange target := by
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  letI := network_partitions_finite vertices action
  refine Eq.trans ?_ (partition_set_operator_native profile exchange target)
  unfold partitionGuardedSet partitionSetOperator
  apply congrArg populationSum
  funext partition
  apply partition_set_coefficient_congr
  intro next mode state bounded
  unfold networkExtendBounded
  have mass : vertices.elements.length = numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
  rw [mass] at bounded
  simp only [dif_pos bounded]
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count next mode state.val).symm

#print axioms partition_set_guarded_physical
end ReducibleFlow.Statement
