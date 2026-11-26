module
public import OwnerSeriesModels
public import NetworkOwnerReturnPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_reflected_private_labels {U : Type} (action : LabelIso U U) (slots : Nat)
    (owner : ElectionSPReversingPhysicalOwner action slots) (slot : Fin slots) :
    electionRMTEquivariantOwnerPrivateStep action (electionSPFlatPositionAction true slots) owner slot =
      electionSPReflectedOwnerCellStepLabels action slots owner slot := by
  apply label_iso_ext
  intro point
  exact Subtype.ext rfl

theorem owner_reflected_factor_graph {U : Type} (action : LabelIso U U) (slots : Nat)
    (owner : ElectionSPReversingPhysicalOwner action slots) (slot : Fin slots)
    (factor : ElectionSPTerminalIrreducibleFactor (ElectionSPReflectedOwnerCell action slots owner slot)) :
    (electionSPReflectedOwnerFactorStep action slots owner slot factor).val =
      transportedRelation (electionSPPhysicalPoleActionLabels true
        (electionRMTEquivariantOwnerPrivateStep action (electionSPFlatPositionAction true slots) owner slot)) factor.val := by
  rw [owner_reflected_private_labels]
  exact election_rmt_action_ENTIRE_factor_actual_graph true _ factor

def ownerReflectedSectionLabels {U : Type} (action : LabelIso U U) (slots : Nat)
    (owner : ElectionSPReversingPhysicalOwner action slots) :
    LabelIso (ElectionRMTGammaCovariantGraphFamily (electionSPFlatPositionAction true slots)
      (ElectionSPActualFunctionFiber action (electionSPFlatPositionAction true slots) owner)
      (fun _ => true) (electionRMTEquivariantOwnerPrivateStep action (electionSPFlatPositionAction true slots) owner))
      (ElectionSPReflectedOwnerFactorSection action slots owner) where
  forward family := ⟨family.val, fun slot => Subtype.ext
    ((owner_reflected_factor_graph action slots owner slot (family.val slot)).trans (family.property slot))⟩
  backward family := ⟨family.val, fun slot =>
    (owner_reflected_factor_graph action slots owner slot (family.val slot)).symm.trans
      (congrArg Subtype.val (family.property slot))⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem owner_reflected_weight_native {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (slots : Nat) (owner : ElectionSPReversingPhysicalOwner action slots) (target : ElectionSPFiniteNetworkState) :
    ownerOrderedWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator vertices action true slots owner target =
      electionSPReflectedOwnerNativeWeight vertices action slots owner target.val := by
  let listing := electionSPActualFunctionFiberListing vertices action (electionSPFlatPositionAction true slots) owner
  let labels := electionRMTEquivariantOwnerPrivateStep action (electionSPFlatPositionAction true slots) owner
  let families := subtypeListing (generalPiListing (finListing slots)
    (fun slot => electionSPSeriesIrreducibleFactorListing (listing slot)))
    (fun factors => ∀ slot, transportedRelation (electionSPPhysicalPoleActionLabels true (labels slot))
      (factors slot).val = (factors (Fin.rev slot)).val)
  let first := fun family : ElectionRMTGammaCovariantGraphFamily (electionSPFlatPositionAction true slots)
      (ElectionSPActualFunctionFiber action (electionSPFlatPositionAction true slots) owner) (fun _ => true) labels =>
    networkSeriesWord generatedNetworkAlgebra ((List.finRange slots).map
      (fun slot => electionSPSeriesFactorFiniteNative (listing slot) (family.val slot))) = some target
  let last := fun family : ElectionSPReflectedOwnerFactorSection action slots owner =>
    electionSPNativeSeriesWord (electionSPReflectedOwnerSectionNativeWord action slots owner family) = some target.val
  let maps := restrictedLabelIso (ownerReflectedSectionLabels action slots owner) first last (by
    intro family
    exact generated_series_gate (fun slot => electionSPSeriesFactorFiniteNative (listing slot) (family.val slot)) target)
  unfold ownerOrderedWeight
  refine (network_owner_weight_physical vertices (finListing slots) action (electionSPFlatPositionAction true slots)
    (fun _ => true) _ owner).trans ?_
  exact cardinality_bijection ⟨subtypeListing families first⟩
    ⟨subtypeListing (electionSPReflectedOwnerFactorSectionListing vertices action slots owner) last⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse

theorem owner_reflected_sum_native (profile : NumericCycleProfile) (slots : Nat) (target : ElectionSPFiniteNetworkState) :
    ownerReflectedCoefficient generatedNetworkAlgebra electionSPNumericGammaEvaluator profile slots target =
      electionSPCanonicalReflectedSeriesNativeCoefficient profile slots target.val := by
  letI := network_owners_finite (numericCycleProfileVertexListing profile) (finListing slots)
    (numericCycleProfilePermutation profile) (electionSPFlatPositionAction true slots)
  refine (listing_sum (electionSPReversingPhysicalOwnerListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) slots)
    (fun owner => ownerOrderedWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator
      (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) true slots owner target)).trans ?_
  unfold electionSPCanonicalReflectedSeriesNativeCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro owner _
  exact owner_reflected_weight_native _ _ slots owner target

#print axioms owner_reflected_sum_native
end ReducibleFlow.Statement
