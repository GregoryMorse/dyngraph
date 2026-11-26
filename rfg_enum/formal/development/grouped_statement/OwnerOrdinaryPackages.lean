module
public import OwnerSeriesModels
public import NetworkOwnerReturnPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_ordinary_private_labels {U : Type} (action : LabelIso U U) {joints : Nat}
    (selected : ElectionSPOrdinaryFixedJointTuple action joints)
    (cycles : PermutationOrbit (electionSPOrdinaryRemainingPermutation action selected) → Fin (joints+1))
    (slot : Fin (joints+1)) :
    electionRMTEquivariantOwnerPrivateStep (electionSPOrdinaryRemainingPermutation action selected)
      (electionSPFlatPositionAction false (joints+1))
      ((electionSPInvariantOwnerOrbitLabels (electionSPOrdinaryRemainingPermutation action selected) (joints+1)).backward cycles) slot =
      electionSPOrdinaryCycleOwnerCellPermutation action ⟨joints, selected, cycles⟩ slot := by
  apply label_iso_ext
  intro point
  exact Subtype.ext rfl

theorem owner_ordinary_factor_graph {U : Type} (action : LabelIso U U) {joints : Nat}
    (selected : ElectionSPOrdinaryFixedJointTuple action joints)
    (cycles : PermutationOrbit (electionSPOrdinaryRemainingPermutation action selected) → Fin (joints+1))
    (slot : Fin (joints+1))
    (factor : ElectionSPTerminalIrreducibleFactor (ElectionSPOrdinaryCycleOwnerCell action ⟨joints, selected, cycles⟩ slot)) :
    (electionSPSeriesFactorRelabel (electionSPOrdinaryCycleOwnerCellPermutation action ⟨joints, selected, cycles⟩ slot) factor).val =
      transportedRelation (electionSPPhysicalPoleActionLabels false
        (electionRMTEquivariantOwnerPrivateStep (electionSPOrdinaryRemainingPermutation action selected)
          (electionSPFlatPositionAction false (joints+1))
          ((electionSPInvariantOwnerOrbitLabels (electionSPOrdinaryRemainingPermutation action selected) (joints+1)).backward cycles) slot)) factor.val := by
  rw [owner_ordinary_private_labels]
  exact election_rmt_action_ENTIRE_factor_actual_graph false _ factor

def ownerOrdinaryFamilyLabels {U : Type} (action : LabelIso U U) {joints : Nat}
    (selected : ElectionSPOrdinaryFixedJointTuple action joints)
    (cycles : PermutationOrbit (electionSPOrdinaryRemainingPermutation action selected) → Fin (joints+1)) :
    let remaining := electionSPOrdinaryRemainingPermutation action selected
    let owner := (electionSPInvariantOwnerOrbitLabels remaining (joints+1)).backward cycles
    LabelIso (ElectionRMTGammaCovariantGraphFamily (electionSPFlatPositionAction false (joints+1))
      (ElectionSPActualFunctionFiber remaining (electionSPFlatPositionAction false (joints+1)) owner) (fun _ => false)
      (electionRMTEquivariantOwnerPrivateStep remaining (electionSPFlatPositionAction false (joints+1)) owner))
      (ElectionSPOrdinaryOwnerFactorFamily action ⟨joints, selected, cycles⟩) where
  forward family slot := ⟨family.val slot, Subtype.ext
    ((owner_ordinary_factor_graph action selected cycles slot (family.val slot)).trans (family.property slot))⟩
  backward family := ⟨(fun slot => (family slot).val), fun slot =>
    (owner_ordinary_factor_graph action selected cycles slot (family slot).val).symm.trans
      (congrArg Subtype.val (family slot).property)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := rfl

theorem owner_ordinary_weight_native {U : Type} (vertices : FiniteListing U) (action : LabelIso U U) {joints : Nat}
    (selected : ElectionSPOrdinaryFixedJointTuple action joints)
    (cycles : PermutationOrbit (electionSPOrdinaryRemainingPermutation action selected) → Fin (joints+1))
    (target : ElectionSPFiniteNetworkState) :
    ownerOrderedWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator
      (electionSPOrdinaryRemainingListing vertices selected) (electionSPOrdinaryRemainingPermutation action selected)
      false (joints+1)
      ((electionSPInvariantOwnerOrbitLabels (electionSPOrdinaryRemainingPermutation action selected) (joints+1)).backward cycles)
      target = electionSPOrdinaryLiteralOwnerNativeWeight vertices action ⟨joints, selected, cycles⟩ target.val := by
  let remaining := electionSPOrdinaryRemainingPermutation action selected
  let owner := (electionSPInvariantOwnerOrbitLabels remaining (joints+1)).backward cycles
  let listing := electionSPActualFunctionFiberListing (electionSPOrdinaryRemainingListing vertices selected)
    remaining (electionSPFlatPositionAction false (joints+1)) owner
  let labels := electionRMTEquivariantOwnerPrivateStep remaining (electionSPFlatPositionAction false (joints+1)) owner
  let families := subtypeListing (generalPiListing (finListing (joints+1))
    (fun slot => electionSPSeriesIrreducibleFactorListing (listing slot)))
    (fun factors => ∀ slot, transportedRelation (electionSPPhysicalPoleActionLabels false (labels slot))
      (factors slot).val = (factors slot).val)
  let first := fun family : ElectionRMTGammaCovariantGraphFamily (electionSPFlatPositionAction false (joints+1))
      (ElectionSPActualFunctionFiber remaining (electionSPFlatPositionAction false (joints+1)) owner) (fun _ => false) labels =>
    networkSeriesWord generatedNetworkAlgebra ((List.finRange (joints+1)).map
      (fun slot => electionSPSeriesFactorFiniteNative (listing slot) (family.val slot))) = some target
  let last := fun family : ElectionSPOrdinaryOwnerFactorFamily action ⟨joints, selected, cycles⟩ =>
    electionSPNativeSeriesWord (electionSPOrdinaryOwnerFamilyNativeWord action ⟨joints, selected, cycles⟩ family) = some target.val
  let maps := restrictedLabelIso (ownerOrdinaryFamilyLabels action selected cycles) first last (by
    intro family
    exact generated_series_gate (fun slot => electionSPSeriesFactorFiniteNative (listing slot) (family.val slot)) target)
  unfold ownerOrderedWeight
  refine (network_owner_weight_physical (electionSPOrdinaryRemainingListing vertices selected) (finListing (joints+1))
    remaining (electionSPFlatPositionAction false (joints+1)) (fun _ => false) _ owner).trans ?_
  refine (cardinality_bijection ⟨subtypeListing families first⟩
    ⟨subtypeListing (electionSPOrdinaryOwnerFactorFamilyListing vertices action ⟨joints, selected, cycles⟩) last⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans ?_
  exact election_sp_owner_histogram_ENTIRE_literal_native_weight_is_actual_GRAPH_inventory vertices action
    ⟨joints, selected, cycles⟩ target.val

theorem owner_ordinary_selected_sum_native {U : Type} (vertices : FiniteListing U) (action : LabelIso U U) {joints : Nat}
    (selected : ElectionSPOrdinaryFixedJointTuple action joints) (target : ElectionSPFiniteNetworkState) :
    ownerOrderedSum generatedNetworkAlgebra electionSPNumericGammaEvaluator
      (electionSPOrdinaryRemainingListing vertices selected) (electionSPOrdinaryRemainingPermutation action selected)
      false (joints+1) target = electionSPOrdinarySelectedJointNativeCoefficient vertices action selected target.val := by
  let remaining := electionSPOrdinaryRemainingPermutation action selected
  let points := electionSPOrdinaryRemainingListing vertices selected
  let labels := electionSPInvariantOwnerOrbitLabels remaining (joints+1)
  letI : Finite (ElectionSPInvariantPhysicalOwner remaining (joints+1)) :=
    network_owners_finite points (finListing (joints+1)) remaining (electionSPFlatPositionAction false (joints+1))
  refine (listing_sum (electionSPInvariantPhysicalOwnerListing points remaining (joints+1))
    (fun owner => ownerOrderedWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator
      points remaining false (joints+1) owner target)).trans ?_
  refine weighted_sum_relabel (electionSPInvariantPhysicalOwnerListing points remaining (joints+1))
    (generalPiListing (electionSPOrdinaryOwnerOrbitListing vertices action selected) (fun _ => finListing (joints+1)))
    labels _ _ ?_
  intro owner
  have same := labels.left_inverse owner
  have correct := owner_ordinary_weight_native vertices action selected (labels.forward owner) target
  rw [same] at correct
  exact correct

theorem owner_ordinary_coefficient_native (profile : NumericCycleProfile) (joints : Nat) (target : ElectionSPFiniteNetworkState) :
    ownerOrdinaryCoefficient generatedNetworkAlgebra electionSPNumericGammaEvaluator profile joints target =
      electionSPNumericOrdinaryHistogramCoefficient electionSPNumericGammaEvaluator profile joints target.val := by
  unfold ownerOrdinaryCoefficient
  rw [owner_ordinary_selected_sum_native]
  change electionSPOrdinaryNumericJointNativeCoefficient profile joints target.val = _
  refine (election_sp_joint_independence_ENTIRE_numeric_owner_SUM_EQUALS_canonical_MULTINOMIAL profile joints target.val).trans ?_
  rw [←election_rmt_histogram_ENTIRE_Gamma_callback_IS_unfuelled_evaluator]
  exact election_sp_numeric_series_ENTIRE_actual_ordinary_histogram_IS_numeric profile joints target.val

#print axioms owner_ordinary_coefficient_native
end ReducibleFlow.Statement
