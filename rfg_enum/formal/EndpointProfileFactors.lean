module
public import EndpointPlacementCounts
public import SccSignedProfileProducts

@[expose] public section

/-! Actual positive bundle, unrestricted graph and physical cross-matrix
counts on EVERY supplied finite permutation/profile; no source count assumed. -/
namespace ReducibleFlow.Formal

variable {V W : Type}

noncomputable def endpointPositiveStrongSetProfileCount (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  finiteCardinality ⟨rootedGraphInvariantListing (numericCycleProfileVertexListing profile)
    (sccSourceDiscreteFamily loops) (numericCycleProfilePermutation profile)⟩

theorem endpoint_positive_strong_set_profile_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    finiteCardinality ⟨rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation⟩ =
      endpointPositiveStrongSetProfileCount loops profile := by
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  let same := inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm
  let labels := actualCycleInventoryConjugacy vertices target permutation canonical same
  let graphs := sccSourceDiscreteGraphRelabelLabels labels permutation canonical
    (actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical same) loops
  exact cardinality_bijection _ _ graphs.forward graphs.backward graphs.left_inverse graphs.right_inverse

theorem endpoint_unrestricted_profile_native_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    finiteCardinality ⟨rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation⟩ =
      2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord profile) := by
  have native := unrestricted_graph_fixed_native_exponent vertices loops permutation (numericCycleProfileIndexListing profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (ggfNumericProfileAtlas vertices permutation profile inventory)
  exact (cardinality_from_listing _ _).trans (native.trans
    (congrArg (fun exponent => 2 ^ exponent) (unrestricted_graph_source_exponent_model loops (unrestrictedCycleProfileWord profile)).symm))

theorem endpoint_cross_profile_native_count (firstVertices : FiniteListing V) (secondVertices : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (left right : NumericCycleProfile)
    (firstInventory : PermutationOrbitInventory firstVertices first = left.multiplicity)
    (secondInventory : PermutationOrbitInventory secondVertices second = right.multiplicity) :
    finiteCardinality ⟨invariantBipartiteEdgeListing firstVertices secondVertices first second⟩ =
      2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right) :=
  (cardinality_from_listing _ _).trans (ggf_cross_fixed_matrix_count firstVertices secondVertices first second
    (numericCycleProfileIndexListing left) (numericCycleProfileIndexListing right)
    (numericCycleProfileIndexLength left) (numeric_cycle_profile_index_positive left)
    (numericCycleProfileIndexLength right) (numeric_cycle_profile_index_positive right)
    (ggfNumericProfileAtlas firstVertices first left firstInventory) (ggfNumericProfileAtlas secondVertices second right secondInventory))

theorem endpoint_nested_complement_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (excluded selected : InvariantPredicate permutation) (disjoint : ∀ v, excluded.val v → ¬ selected.val v) :
    PermutationOrbitInventory
      (subtypeListing (subtypeListing vertices (fun v => ¬ excluded.val v)) (fun v => selected.val v.val))
      (invariantSubsetPermutation (invariantSubsetPermutation permutation (complementInvariantPredicate permutation excluded))
        (endpointSinkInSourceComplement permutation excluded selected)) =
      PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) :=
  permutation_orbit_inventory_relabel _ _ (endpointSinkComplementLabels excluded.val selected.val disjoint) _ _
    (endpoint_sink_complement_permutation_commutes permutation excluded selected disjoint)

end ReducibleFlow.Formal

