module
public import OwnerJointModels
public import OwnerOrdinaryPackages
public import OwnerReflectedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_joint_ordinary_native {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (count : Nat) (target : ElectionSPFiniteNetworkState) :
    ownerJointCoefficient generatedNetworkAlgebra electionSPNumericGammaEvaluator vertices action false count target =
      electionSPFallingPhysicalChoices (permutationFixedPointListing vertices action).elements.length count *
        electionSPOrdinaryNumericJointNativeCoefficient (electionSPAfterOrdinaryJointsProfile vertices action count) count target.val := by
  letI := owner_joints_finite vertices action false count
  unfold ownerJointCoefficient
  refine (listing_sum (ownerJointListing vertices action false count) _).trans ?_
  refine Eq.trans ?_ (election_sp_joint_independence_ENTIRE_actual_joint_SUM_is_FALLING_numeric_coefficient
    vertices action count target.val)
  apply congrArg List.sum
  apply List.map_congr_left
  intro joints _
  exact owner_ordinary_selected_sum_native vertices action joints target

theorem owner_joint_reflected_selected_native {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    {count : Nat} (joints : ElectionSPReversingPhysicalJointTuple action count) (target : ElectionSPFiniteNetworkState) :
    ownerOrderedSum generatedNetworkAlgebra electionSPNumericGammaEvaluator (electionSPReversingRemainingListing vertices joints)
      (electionSPReversingRemainingPermutation action joints) true (count+1) target =
      electionSPReversingSelectedJointNativeCoefficient vertices action joints target.val := by
  let points := electionSPReversingRemainingListing vertices joints
  let remaining := electionSPReversingRemainingPermutation action joints
  letI : Finite (ElectionSPReversingPhysicalOwner remaining (count+1)) :=
    network_owners_finite points (finListing (count+1)) remaining (electionSPFlatPositionAction true (count+1))
  refine (listing_sum (electionSPReversingPhysicalOwnerListing points remaining (count+1))
    (fun owner => ownerOrderedWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator
      points remaining true (count+1) owner target)).trans ?_
  unfold electionSPReversingSelectedJointNativeCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  exact owner_reflected_weight_native points remaining (count+1) owner target

theorem owner_joint_reflected_native {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (count : Nat) (target : ElectionSPFiniteNetworkState) :
    ownerJointCoefficient generatedNetworkAlgebra electionSPNumericGammaEvaluator vertices action true count target =
      (2^(count/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices action 2) (count/2) *
        (if count%2=1 then (permutationFixedPointListing vertices action).elements.length else 1)) *
        electionSPCanonicalReflectedSeriesNativeCoefficient (electionSPAfterReversingJointsProfile vertices action count)
          (count+1) target.val := by
  letI := owner_joints_finite vertices action true count
  unfold ownerJointCoefficient
  refine (listing_sum (ownerJointListing vertices action true count) _).trans ?_
  refine Eq.trans ?_ (election_sp_reflected_cells_ENTIRE_weighted_actual_joint_SUM_IS_PHASE_FALLING_canonical
    vertices action count target.val)
  apply congrArg List.sum
  apply List.map_congr_left
  intro joints _
  exact owner_joint_reflected_selected_native vertices action joints target

theorem owner_joint_series_physical (profile : NumericCycleProfile) (exchange : Bool) (target : ElectionSPFiniteNetworkState) :
    ownerJointSeriesOperator generatedNetworkAlgebra electionSPNumericGammaEvaluator profile exchange target =
      electionSPActualNumericSeriesGetter profile exchange target.val := by
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  cases exchange with
  | false =>
    have physical := election_sp_joint_independence_ENTIRE_original_SOURCE_native_FALLING_numeric_SUM vertices action
      (electionSPActualSeriesFixedGraphListing vertices action false) target.val
    refine Eq.trans ?_ physical.symm
    unfold ownerJointSeriesOperator ownerJointOrders
    simp only [Bool.false_eq_true, ite_false, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    exact owner_joint_ordinary_native vertices action order.val.val target
  | true =>
    have physical := election_sp_reflected_cells_ENTIRE_original_SOURCE_native_PHASE_FALLING_CANONICAL_SECTION_SUM vertices action
      (electionSPActualSeriesFixedGraphListing vertices action true) target.val
    refine Eq.trans ?_ physical.symm
    unfold ownerJointSeriesOperator ownerJointOrders
    simp only [ite_true, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro order _
    exact owner_joint_reflected_native vertices action order.val.val target

#print axioms owner_joint_series_physical
end ReducibleFlow.Statement
