module
public import NetworkOwnerPackages

/-! Physical correctness of the shared ownership weight, without a ring
degree, dihedral phase or histogram. This is the common return lemma needed
to replace the separate ordinary/reflected S arithmetic. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The retained full native code of one actual returned Gamma graph. -/
def networkOwnerReturnedCode {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots)
    (graph : ElectionRMTGammaActualReturnedGraph indices slots (ElectionSPActualFunctionFiber source slots owner)
      exchange (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit) : ElectionSPFiniteNetworkState :=
  electionSPSeriesFactorFiniteNative
    (electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit)) graph.val

/-- Full returned graph/native fiber, with genuine graph fixedness. -/
def networkOwnerReturnedCellListing {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots)
    (code : ElectionSPFiniteNetworkState) :=
  subtypeListing (electionRMTGammaActualReturnedGraphListing indices slots (ElectionSPActualFunctionFiber source slots owner)
    exchange (electionRMTEquivariantOwnerPrivateStep source slots owner)
    (electionSPActualFunctionFiberListing vertices source slots owner) orbit)
    (fun graph => networkOwnerReturnedCode vertices indices source slots exchange owner orbit graph = code)

theorem network_owner_returned_cell_count {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (owner : ElectionSPActualEquivariantFunction source slots) (orbit : PermutationOrbit slots)
    (code : ElectionSPFiniteNetworkState) :
    finiteCardinality ⟨networkOwnerReturnedCellListing vertices indices source slots exchange owner orbit code⟩ =
      electionSPNumericGammaEvaluator (networkOwnerProfile vertices indices source slots owner orbit)
        (networkSlotParity slots exchange (finiteOrbitPeriod indices slots orbit)
          (permutationOrbitRepresentative slots orbit)) code := by
  let cells := ElectionSPActualFunctionFiber source slots owner
  let points := electionSPActualFunctionFiberListing vertices source slots owner (permutationOrbitRepresentative slots orbit)
  let returned := electionRMTGammaOrbitReturnPrivateLabels indices slots cells
    (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit
  let parity := electionRMTGammaOrbitReturnPoleParity indices slots exchange orbit
  let target := subtypeListing (electionSPActualGammaFixedGraphListing points returned parity)
    (fun graph => electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1) = code.val)
  let maps : LabelIso {graph : ElectionRMTGammaActualReturnedGraph indices slots cells exchange
        (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit //
      networkOwnerReturnedCode vertices indices source slots exchange owner orbit graph = code}
    {graph : ElectionSPActualReturnedIrreducibleFactor returned parity //
      electionOriginalBlockFiniteCode graph.val.val (Sum.inl 0) (Sum.inl 1) = code.val} := {
    forward graph := ⟨graph.val, congrArg Subtype.val graph.property⟩
    backward graph := ⟨graph.val, Subtype.ext graph.property⟩
    left_inverse _ := Subtype.ext rfl
    right_inverse _ := Subtype.ext rfl }
  have count := (cardinality_bijection
    ⟨networkOwnerReturnedCellListing vertices indices source slots exchange owner orbit code⟩ ⟨target⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse).trans
      (election_sp_unfuelled_ENTIRE_original_physical_Gamma_count points returned parity code)
  have same : (actualPermutationNumericProfile points returned).multiplicity =
      (networkOwnerProfile vertices indices source slots owner orbit).multiplicity :=
    permutation_orbit_inventory_relabel points points (LabelIso.identity _) returned _
      (fun point => election_rmt_direct_return_ENTIRE_Gamma_private_return_IS_function_fiber_return
        source indices slots owner orbit point)
  refine count.trans ((network_native_gamma_inventory _ _ same parity code).trans ?_)
  apply congrArg (fun mode => electionSPNumericGammaEvaluator
    (networkOwnerProfile vertices indices source slots owner orbit) mode code)
  exact (network_slot_parity_native slots exchange _ _).symm

/-- One returned code family expands to the full covariant graph family's
native codes at EVERY slot, before any whole-word acceptance restriction. -/
theorem network_owner_returned_family_codes {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (owner : ElectionSPActualEquivariantFunction source slots)
    (graphs : (orbit : PermutationOrbit slots) → ElectionRMTGammaActualReturnedGraph indices slots
      (ElectionSPActualFunctionFiber source slots owner) exchange
      (electionRMTEquivariantOwnerPrivateStep source slots owner) orbit) :
    (fun slot => electionSPSeriesFactorFiniteNative (electionSPActualFunctionFiberListing vertices source slots owner slot)
      (((electionRMTGammaWholeActualReturnGraphLabels indices slots (ElectionSPActualFunctionFiber source slots owner)
        exchange (electionRMTEquivariantOwnerPrivateStep source slots owner)).backward graphs).val slot)) =
      networkReturnedExpansion generatedNetworkAlgebra indices slots exchange
        (fun orbit => networkOwnerReturnedCode vertices indices source slots exchange owner orbit (graphs orbit)) := by
  rw [network_returned_expansion_native]
  exact election_rmt_return_product_ENTIRE_BACKWARD_ALL_slots_FULL_native indices slots
    (ElectionSPActualFunctionFiber source slots owner) exchange
    (electionRMTEquivariantOwnerPrivateStep source slots owner)
    (electionSPActualFunctionFiberListing vertices source slots owner) graphs

theorem network_owner_weight_physical {U I : Type} (vertices : FiniteListing U) (indices : FiniteListing I)
    (source : LabelIso U U) (slots : LabelIso I I) (exchange : I → Bool)
    (gate : (I → ElectionSPFiniteNetworkState) → Prop)
    (owner : ElectionSPActualEquivariantFunction source slots) :
    networkOwnerWeight generatedNetworkAlgebra electionSPNumericGammaEvaluator vertices indices source slots exchange gate owner =
      finiteCardinality ⟨subtypeListing
        (subtypeListing (generalPiListing indices (fun slot => electionSPSeriesIrreducibleFactorListing
          (electionSPActualFunctionFiberListing vertices source slots owner slot)))
          (fun factors => ∀ slot, transportedRelation
            (electionSPPhysicalPoleActionLabels (exchange slot) (electionRMTEquivariantOwnerPrivateStep source slots owner slot))
            (factors slot).val = (factors (slots.forward slot)).val))
        (fun family => gate (fun slot => electionSPSeriesFactorFiniteNative
          (electionSPActualFunctionFiberListing vertices source slots owner slot) (family.val slot)))⟩ := by
  let cells := ElectionSPActualFunctionFiber source slots owner
  let listing := electionSPActualFunctionFiberListing vertices source slots owner
  let labels := electionRMTEquivariantOwnerPrivateStep source slots owner
  let returned := electionRMTGammaActualReturnedGraphListing indices slots cells exchange labels listing
  let orbits := permutationOrbitListing indices slots
  let observe := networkOwnerReturnedCode vertices indices source slots exchange owner
  let accept := fun codes => gate (electionRMTGammaReturnedNativeExpansion indices slots exchange codes)
  let sourceFilter := fun family : ElectionRMTGammaCovariantGraphFamily slots cells exchange labels =>
    gate (fun slot => electionSPSeriesFactorFiniteNative (listing slot) (family.val slot))
  let targetFilter := fun graphs : (orbit : PermutationOrbit slots) → ElectionRMTGammaActualReturnedGraph
      indices slots cells exchange labels orbit => accept (fun orbit => observe orbit (graphs orbit))
  let whole := electionRMTGammaWholeActualReturnGraphLabels indices slots cells exchange labels
  have compatible family : sourceFilter family ↔ targetFilter (whole.forward family) := by
    have same := network_owner_returned_family_codes vertices indices source slots exchange owner (whole.forward family)
    rw [whole.left_inverse] at same
    rw [network_returned_expansion_native] at same
    exact Iff.of_eq (congrArg gate same)
  let maps := restrictedLabelIso whole sourceFilter targetFilter compatible
  let families := subtypeListing (generalPiListing indices (fun slot => electionSPSeriesIrreducibleFactorListing (listing slot)))
    (fun factors => ∀ slot, transportedRelation (electionSPPhysicalPoleActionLabels (exchange slot) (labels slot))
      (factors slot).val = (factors (slots.forward slot)).val)
  have moved := cardinality_bijection ⟨subtypeListing families sourceFilter⟩
    ⟨subtypeListing (generalPiListing orbits returned) targetFilter⟩
    maps.forward maps.backward maps.left_inverse maps.right_inverse
  have product := election_sp_monodromy_ENTIRE_independent_inventory_PRODUCT orbits returned
    electionSPFiniteGeneratedStateListing observe accept
  refine Eq.trans ?_ (moved.trans product).symm
  letI := network_state_finite generatedNetworkAlgebra
  letI := network_orbits_finite indices slots
  unfold networkOwnerWeight
  have reindexed := population_subtype_sum_iff
    (fun codes : PermutationOrbit slots → ElectionSPFiniteNetworkState =>
      gate (networkReturnedExpansion generatedNetworkAlgebra indices slots exchange codes)) accept
    (fun codes => Iff.of_eq (congrArg gate (network_returned_expansion_native indices slots exchange codes)))
    (fun codes => populationProduct (fun orbit => electionSPNumericGammaEvaluator
      (networkOwnerProfile vertices indices source slots owner orbit)
      (networkSlotParity slots exchange (finiteOrbitPeriod indices slots orbit)
        (permutationOrbitRepresentative slots orbit)) (codes orbit)))
  refine reindexed.trans ?_
  rw [listing_sum (subtypeListing (generalPiListing orbits (fun _ => electionSPFiniteGeneratedStateListing)) accept)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  rw [listing_product orbits]
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact (network_owner_returned_cell_count vertices indices source slots exchange owner orbit (codes.val orbit)).symm

#print axioms network_owner_weight_physical
end ReducibleFlow.Statement
