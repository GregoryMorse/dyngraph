module
public import StrongSetAllPeriods
public import AnchoredRawProfileCounts
public import SccSignedProfileCounts

@[expose] public section

/-! Actual whole single-orbit graph coefficients for the raw marked
cycle-index product. Empty carriers contribute no nonempty Strong atom. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def rawStrongSingleOrbitProfileFixed (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile) (numericStrongSingleOrbitContent loops profile)

noncomputable def rawStrongSingleOrbitProfileCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  -(arithmeticCycleClassWeight profile : Int) * (rawStrongSingleOrbitProfileFixed loops profile : Nat)

theorem raw_strong_single_orbit_fixed_profile_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) (anchor : V) (loops : Bool) :
    strongSetSingleOrbitCount vertices permutation anchor loops = rawStrongSingleOrbitProfileFixed loops profile := by
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  let compatible := inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm
  let labels := actualCycleInventoryConjugacy vertices target permutation canonical compatible
  let atlas : PermutationCycleAtlas permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) :=
    ⟨labels, actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical compatible⟩
  have size := (bijection_listing_length vertices target labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (numeric_cycle_profile_vertex_weight profile)
  have count := strong_set_single_orbit_full_numeric_count vertices (numericCycleProfileIndexListing profile)
    permutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) atlas
    profile (numeric_cycle_profile_index_inventory profile) anchor loops
  rw [strong_set_single_orbit_whole_literal_graph_count, size] at count
  exact count

theorem raw_strong_single_orbit_literal_profile_cell (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) (anchor : V) (loops : Bool) :
    rawStrongSingleOrbitProfileCell loops profile =
      -(arithmeticCycleClassWeight profile : Int) *
        (finiteCardinality ⟨strongSetSingleOrbitGraphListing vertices permutation anchor loops⟩ : Nat) := by
  rw [strong_set_single_orbit_whole_literal_graph_count,
    raw_strong_single_orbit_fixed_profile_model vertices permutation profile inventory anchor loops]
  rfl

theorem raw_strong_single_orbit_empty_profile_cell (loops : Bool) (profile : NumericCycleProfile)
    (empty : numericCycleProfileWeight profile = 0) : rawStrongSingleOrbitProfileCell loops profile = 0 := by
  unfold rawStrongSingleOrbitProfileCell rawStrongSingleOrbitProfileFixed
  rw [empty, nat_prefix_sum_zero, Int.natCast_zero, Int.mul_zero]

noncomputable def rawStrongAnchorCutWeight (vertices : FiniteListing V) (loops : Bool) {anchor : V}
    (data : RawAnchorPermutationCut V anchor) : Int :=
  -(strongSetSingleOrbitCount (subtypeListing vertices data.snd.val.val)
    (invariantSubsetPermutation data.fst data.snd.val) ⟨anchor, data.snd.property⟩ loops : Nat) *
      sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ data.snd.val.val v))
        (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd.val)) loops

noncomputable def rawStrongAnchorProfileFixed (loops : Bool) (left right : NumericCycleProfile) : Int :=
  -(rawStrongSingleOrbitProfileFixed loops left : Nat) * sccSourceProfileFixedSigned loops right

theorem raw_strong_anchor_actual_profile_weight (vertices : FiniteListing V) (loops : Bool) {anchor : V}
    (data : RawAnchorPermutationCut V anchor) :
    rawStrongAnchorCutWeight vertices loops data = rawStrongAnchorProfileFixed loops
      (cyclePartitionNumericProfile (rawAnchorSplitProfileTag vertices data).fst.val
        (rawAnchorSplitProfileTag vertices data).snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - (rawAnchorSplitProfileTag vertices data).fst.val)
        (rawAnchorSplitProfileTag vertices data).snd.fst) := by
  let profile := rawAnchorSplitProfileTag vertices data
  have exactProfile := (scc_source_split_profile_tag_iff vertices ⟨data.fst, data.snd.val⟩ profile).mp rfl
  unfold rawStrongAnchorCutWeight rawStrongAnchorProfileFixed
  rw [raw_strong_single_orbit_fixed_profile_model (subtypeListing vertices data.snd.val.val)
    (invariantSubsetPermutation data.fst data.snd.val)
      (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) exactProfile.2.1 ⟨anchor, data.snd.property⟩ loops,
    scc_source_profile_fixed_signed_count (subtypeListing vertices (fun v => ¬ data.snd.val.val v))
      (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd.val)) loops
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) exactProfile.2.2]

noncomputable def rawStrongAnchorProfileProductCell (n : Nat) (loops : Bool) (left right : NumericCycleProfile) : Int :=
  (Binomial (n - 1) (numericCycleProfileWeight right) : Int) *
    rawStrongSingleOrbitProfileCell loops left * sccSourceProfileSignedCell loops right

theorem raw_strong_anchor_profile_product_full_scale (n : Nat) (loops : Bool) (left right : NumericCycleProfile) :
    rawStrongAnchorProfileProductCell n loops left right = rawStrongAnchorProfileFixed loops left right *
      (Binomial (n - 1) (numericCycleProfileWeight right) *
        (arithmeticCycleClassWeight left * arithmeticCycleClassWeight right) : Nat) := by
  unfold rawStrongAnchorProfileProductCell rawStrongAnchorProfileFixed rawStrongSingleOrbitProfileCell sccSourceProfileSignedCell
  simp only [Int.natCast_mul, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

end ReducibleFlow.Formal

