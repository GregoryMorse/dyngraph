module
public import OwnerJointPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_return_profile_bounded {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (action : LabelIso U U) (slots : LabelIso I I) (owner : ElectionSPActualEquivariantFunction action slots)
    (orbit : PermutationOrbit slots) :
    numericCycleProfileWeight (networkOwnerProfile vertices indices action slots owner orbit) ≤ vertices.elements.length := by
  unfold networkOwnerProfile electionSPActualFunctionFiberReturnProfile
  rw [actual_permutation_numeric_profile_weight]
  change (subtypeListing vertices (fun v => owner.val v = permutationOrbitRepresentative slots orbit)).elements.length ≤ _
  rw [selection_size_listing]
  exact selection_size_bound _ _

theorem owner_weight_congr (machine : NetworkRecognizer) (first last : NetworkLookup machine)
    {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I) (action : LabelIso U U)
    (slots : LabelIso I I) (exchange : I → Bool) (gate : (I → machine.State) → Prop)
    (owner : ElectionSPActualEquivariantFunction action slots)
    (same : ∀ profile mode state, numericCycleProfileWeight profile ≤ vertices.elements.length →
      first profile mode state = last profile mode state) :
    networkOwnerWeight machine first vertices indices action slots exchange gate owner =
      networkOwnerWeight machine last vertices indices action slots exchange gate owner := by
  letI := network_state_finite machine
  letI := network_orbits_finite indices slots
  unfold networkOwnerWeight
  apply congrArg populationSum
  funext codes
  apply congrArg populationProduct
  funext orbit
  exact same _ _ _ (owner_return_profile_bounded vertices indices action slots owner orbit)

theorem owner_ordered_sum_congr (machine : NetworkRecognizer) (first last : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) (action : LabelIso U U) (exchange : Bool) (slots : Nat) (target : machine.State)
    (same : ∀ profile mode state, numericCycleProfileWeight profile ≤ vertices.elements.length →
      first profile mode state = last profile mode state) :
    ownerOrderedSum machine first vertices action exchange slots target =
      ownerOrderedSum machine last vertices action exchange slots target := by
  letI := network_owners_finite vertices (finListing slots) action (electionSPFlatPositionAction exchange slots)
  unfold ownerOrderedSum networkOwnerSum
  apply congrArg populationSum
  funext owner
  exact owner_weight_congr machine first last vertices (finListing slots) action
    (electionSPFlatPositionAction exchange slots) _ _ owner same

theorem owner_joint_stock_size {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (count : Nat) (joints : OwnerJoints action exchange count) :
    count + (ownerJointStockListing vertices action exchange count joints).elements.length = vertices.elements.length := by
  cases exchange with
  | false => exact election_sp_owner_profile_ENTIRE_selected_joints_actual_population_size vertices action joints
  | true => exact election_sp_remainder_ENTIRE_original_private_population_size vertices action joints

theorem owner_joint_orders_positive {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (count : Nat) (member : count ∈ ownerJointOrders vertices action exchange) : 0 < count := by
  cases exchange <;> unfold ownerJointOrders at member
  · simp only [Bool.false_eq_true, ite_false] at member
    obtain ⟨order, _, rfl⟩ := List.mem_map.mp member
    exact order.property
  · simp only [ite_true] at member
    obtain ⟨order, _, rfl⟩ := List.mem_map.mp member
    exact order.property

theorem owner_joint_coefficient_congr (machine : NetworkRecognizer) (first last : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) (action : LabelIso U U) (exchange : Bool)
    (count : Nat) (positive : 0 < count) (target : machine.State)
    (same : ∀ profile mode state, numericCycleProfileWeight profile < vertices.elements.length →
      first profile mode state = last profile mode state) :
    ownerJointCoefficient machine first vertices action exchange count target =
      ownerJointCoefficient machine last vertices action exchange count target := by
  letI := owner_joints_finite vertices action exchange count
  unfold ownerJointCoefficient
  apply congrArg populationSum
  funext joints
  apply owner_ordered_sum_congr
  intro profile mode state bounded
  apply same
  have size := owner_joint_stock_size vertices action exchange count joints
  omega

theorem owner_joint_series_congr (machine : NetworkRecognizer) (first last : NetworkLookup machine)
    (profile : NumericCycleProfile) (exchange : Bool) (target : machine.State)
    (same : ∀ next mode state, numericCycleProfileWeight next < numericCycleProfileWeight profile →
      first next mode state = last next mode state) :
    ownerJointSeriesOperator machine first profile exchange target =
      ownerJointSeriesOperator machine last profile exchange target := by
  unfold ownerJointSeriesOperator
  apply congrArg List.sum
  apply List.map_congr_left
  intro count member
  apply owner_joint_coefficient_congr machine first last _ _ exchange count
    (owner_joint_orders_positive _ _ exchange count member) target
  intro next mode state smaller
  exact same next mode state (smaller.trans_eq (numeric_cycle_profile_vertex_weight profile))

theorem owner_joint_guarded_physical (profile : NumericCycleProfile) (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    ownerJointGuardedSeries generatedNetworkAlgebra profile
      (fun next _ mode state => electionSPActualNumericGammaGetter next mode state) exchange target =
      electionSPActualNumericSeriesGetter profile exchange target.val := by
  unfold ownerJointGuardedSeries
  refine (owner_joint_series_congr generatedNetworkAlgebra _ electionSPNumericGammaEvaluator profile exchange target ?_).trans
    (owner_joint_series_physical profile exchange target)
  intro next mode state smaller
  unfold networkExtendStrict
  rw [dite_eq_left smaller]
  exact (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count next mode state).symm

#print axioms owner_joint_guarded_physical
end ReducibleFlow.Statement
