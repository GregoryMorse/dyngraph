module
public import SccSignedGraphRelabeling
public import GgfUnrestrictedProfileProduct
public import FixedMarkedSinkCounting

@[expose] public section

/-! Actual signed SCC-discrete fixed counts and whole permutation-class
coefficients for every numeric cycle profile. No inverse evaluator or
counting callback is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def sccSourceProfileFixedSigned (loops : Bool) (profile : NumericCycleProfile) : Int :=
  sccSourceDiscreteSignedCount (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) loops

noncomputable def sccSourceProfileSignedCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile : Int) * sccSourceProfileFixedSigned loops profile

theorem scc_source_profile_fixed_signed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    sccSourceDiscreteSignedCount vertices permutation loops = sccSourceProfileFixedSigned loops profile :=
  scc_source_discrete_signed_count_same_inventory vertices (numericCycleProfileVertexListing profile)
    permutation (numericCycleProfilePermutation profile)
    (inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm) loops

noncomputable def sccSourceProfileGraphListing (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) :=
  sigmaListing (tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity)
    (fun permutation => rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation.val)

theorem scc_source_profile_whole_signed_class (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((sccSourceProfileGraphListing vertices loops profile).elements.map (fun data =>
      AlternatingSign (sccSourceGraphOrbitCount vertices data.fst.val data.snd.val.val data.snd.property))).sum =
      sccSourceProfileSignedCell loops profile := by
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity
  have expanded := weighted_sigma_sum_integer permutations
    (fun permutation => rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation.val)
    (fun data => AlternatingSign (sccSourceGraphOrbitCount vertices data.fst.val data.snd.val.val data.snd.property))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => scc_source_profile_fixed_signed_count vertices permutation.val loops profile permutation.property))
  refine expanded.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile size
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  exact Int.mul_comm _ _

theorem scc_source_profile_signed_cell_fixed_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    sccSourceProfileSignedCell loops profile =
      (arithmeticCycleClassWeight profile : Int) * sccSourceDiscreteSignedCount vertices permutation loops := by
  rw [scc_source_profile_fixed_signed_count vertices permutation loops profile inventory]
  rfl

theorem scc_source_profile_fixed_signed_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    sccSourceProfileFixedSigned loops first = sccSourceProfileFixedSigned loops second :=
  scc_source_discrete_signed_count_same_inventory (numericCycleProfileVertexListing first)
    (numericCycleProfileVertexListing second) (numericCycleProfilePermutation first) (numericCycleProfilePermutation second)
    ((numeric_cycle_profile_permutation_inventory first).trans (same.trans
      (numeric_cycle_profile_permutation_inventory second).symm)) loops

end ReducibleFlow.Formal

