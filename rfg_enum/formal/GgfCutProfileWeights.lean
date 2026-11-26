module
public import GgfCutPermutations
public import GgfSelectedGraphCounts
public import NumericCombinedCycleProfiles

@[expose] public section

/-! The actual permutation/subset factor in _mul_ggf. All full
permutations and all subsets of the specified size are counted once. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev GgfCutProfilePermutation (vertices : FiniteListing V) (selected : V → Prop)
    (left right : NumericCycleProfile) :=
  {permutation : GgfCutPermutation selected //
    PermutationOrbitInventory (subtypeListing vertices selected)
      (ggfCutPermutationSplit permutation).fst = left.multiplicity ∧
    PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected v))
      (ggfCutPermutationSplit permutation).snd = right.multiplicity}

noncomputable def ggfCutProfilePermutationLabels (vertices : FiniteListing V) (selected : V → Prop)
    (left right : NumericCycleProfile) : LabelIso (GgfCutProfilePermutation vertices selected left right)
      (TagFiber (PermutationOrbitInventory (subtypeListing vertices selected)) left.multiplicity ×
        TagFiber (PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected v))) right.multiplicity) where
  forward permutation :=
    (⟨(ggfCutPermutationSplit permutation.val).fst, permutation.property.1⟩,
      ⟨(ggfCutPermutationSplit permutation.val).snd, permutation.property.2⟩)
  backward pair := ⟨ggfCutPermutationJoin (pair.fst.val, pair.snd.val), by
    have same := ggf_cut_permutation_split_join (pair.fst.val, pair.snd.val)
    exact ⟨(congrArg (fun perms => PermutationOrbitInventory (subtypeListing vertices selected) perms.fst) same).trans
        pair.fst.property,
      (congrArg (fun perms => PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected v)) perms.snd) same).trans
        pair.snd.property⟩⟩
  left_inverse permutation := Subtype.ext (ggf_cut_permutation_join_split permutation.val)
  right_inverse pair := by
    have same := ggf_cut_permutation_split_join (pair.fst.val, pair.snd.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same))

noncomputable def ggfCutProfilePermutationListing (vertices : FiniteListing V) (selected : V → Prop)
    (left right : NumericCycleProfile) : FiniteListing (GgfCutProfilePermutation vertices selected left right) :=
  subtypeListing (ggfCutPermutationListing vertices selected) _

theorem ggf_cut_profile_whole_class_factor (vertices : FiniteListing V) (selected : V → Prop)
    (left right : NumericCycleProfile) :
    (ggfCutProfilePermutationListing vertices selected left right).elements.length =
      permutationCycleInventoryWeight (subtypeListing vertices selected) left.multiplicity *
        permutationCycleInventoryWeight (subtypeListing vertices (fun v => ¬ selected v)) right.multiplicity := by
  let labels := ggfCutProfilePermutationLabels vertices selected left right
  have same := bijection_listing_length (ggfCutProfilePermutationListing vertices selected left right)
    (productListing
      (tagFiberListing (labelIsoListing (subtypeListing vertices selected))
        (PermutationOrbitInventory (subtypeListing vertices selected)) left.multiplicity)
      (tagFiberListing (labelIsoListing (subtypeListing vertices (fun v => ¬ selected v)))
        (PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected v))) right.multiplicity))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact same.trans (listProduct_length _ _)

theorem ggf_cut_profile_native_class_factor (vertices : FiniteListing V) (selected : V → Prop)
    (left right : NumericCycleProfile)
    (leftSize : (subtypeListing vertices selected).elements.length = numericCycleProfileWeight left)
    (rightSize : (subtypeListing vertices (fun v => ¬ selected v)).elements.length = numericCycleProfileWeight right) :
    (ggfCutProfilePermutationListing vertices selected left right).elements.length =
      arithmeticCycleClassWeight left * arithmeticCycleClassWeight right := by
  rw [ggf_cut_profile_whole_class_factor,
    permutation_inventory_weight_of_profile_size _ left leftSize,
    permutation_inventory_weight_of_profile_size _ right rightSize]

theorem ggf_cut_profile_whole_inventory (vertices : FiniteListing V) (selected : V → Prop)
    (left right : NumericCycleProfile) (permutation : GgfCutProfilePermutation vertices selected left right) :
    PermutationOrbitInventory vertices permutation.val.val = (numericCycleProfileSum left right).multiplicity := by
  funext length
  have split := invariant_selection_cycle_inventory_split vertices permutation.val.val
    (ggfCutPermutationSelected permutation.val) length
  change PermutationOrbitInventory vertices permutation.val.val length =
    PermutationOrbitInventory (subtypeListing vertices selected) (ggfCutPermutationSplit permutation.val).fst length +
    PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected v))
      (ggfCutPermutationSplit permutation.val).snd length at split
  rw [permutation.property.1, permutation.property.2] at split
  exact split

noncomputable def ggfSizedCutProfilePermutationListing (vertices : FiniteListing V)
    (left right : NumericCycleProfile) :
    FiniteListing (Sigma (fun selected : {selected : V → Prop //
      selectionSize vertices.elements selected = numericCycleProfileWeight left} =>
        GgfCutProfilePermutation vertices selected.val left right)) :=
  sigmaListing (subsetSizeListing vertices (numericCycleProfileWeight left)) (fun selected =>
    ggfCutProfilePermutationListing vertices selected.val left right)

theorem ggf_sized_cut_profile_binomial_factor (vertices : FiniteListing V) (left right : NumericCycleProfile)
    (size : vertices.elements.length = numericCycleProfileWeight left + numericCycleProfileWeight right) :
    (ggfSizedCutProfilePermutationListing vertices left right).elements.length =
      Binomial vertices.elements.length (numericCycleProfileWeight left) *
        (arithmeticCycleClassWeight left * arithmeticCycleClassWeight right) := by
  change (listSigma _ _).length = _
  rw [listSigma_length]
  have values : ((subsetSizeListing vertices (numericCycleProfileWeight left)).elements.map (fun selected =>
      (ggfCutProfilePermutationListing vertices selected.val left right).elements.length)) =
      (subsetSizeListing vertices (numericCycleProfileWeight left)).elements.map
        (fun _ => arithmeticCycleClassWeight left * arithmeticCycleClassWeight right) := by
    apply List.map_congr_left
    intro selected _
    have leftSize := (selection_size_listing vertices selected.val).trans selected.property
    have total := subset_and_complement_size vertices selected.val
    have rightSize : (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length = numericCycleProfileWeight right := by
      omega
    exact ggf_cut_profile_native_class_factor vertices selected.val left right leftSize rightSize
  rw [values, sum_map_constant]
  have count := finite_subset_size_count vertices (numericCycleProfileWeight left)
  rw [cardinality_from_listing _ (subsetSizeListing vertices (numericCycleProfileWeight left))] at count
  rw [count]

end ReducibleFlow.Formal

