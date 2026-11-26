module
public import SccSourceProfileCoordinates
public import RootAnchorSubsetGrouping
public import NumericCycleVectorComplements

@[expose] public section

/-! Whole marked-vertex permutation/profile fibers for raw cycle-index
products. The full permutation need not fix the marked vertex. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RawAnchorSizedSubset (vertices : FiniteListing V) (anchor : V) (size : Nat) :=
  {selected : UnrootedAnchorBlock V anchor // selectionSize vertices.elements selected.val = size}

noncomputable def rawAnchorSizedSubsetListing (vertices : FiniteListing V) (anchor : V) (size : Nat) :
    FiniteListing (RawAnchorSizedSubset vertices anchor size) :=
  subtypeListing (unrootedAnchorBlockListing vertices anchor) _

theorem raw_anchor_sized_subset_binomial (vertices : FiniteListing V) (anchor : V) (size : Nat)
    (bounded : size ≤ vertices.elements.length) :
    (rawAnchorSizedSubsetListing vertices anchor size).elements.length =
      Binomial (vertices.elements.length - 1) (vertices.elements.length - size) := by
  classical
  have nPositive := finite_listing_positive vertices anchor
  by_cases zero : size = 0
  · subst size
    have empty := cardinality_empty ⟨rawAnchorSizedSubsetListing vertices anchor 0⟩ (by
      intro selected
      have positive := root_anchor_selected_size vertices anchor selected.val
      have size := (selection_size_listing vertices selected.val.val).trans selected.property
      omega)
    rw [cardinality_from_listing _ (rawAnchorSizedSubsetListing vertices anchor 0)] at empty
    rw [empty, Nat.sub_zero, binomial_above _ _ (by omega)]
  · let rest := subtypeListing vertices (fun v => v ≠ anchor)
    let labels := markedSubtypeLabels (rootAnchorSubsetLabels anchor)
      (fun selected => selectionSize vertices.elements selected.val = size)
      (fun selected => selectionSize rest.elements selected = size - 1) (by
        intro selected
        have actual := (selection_size_listing vertices selected.val).symm.trans
          (root_anchor_selected_size vertices anchor selected)
        change selectionSize vertices.elements selected.val =
          1 + selectionSize rest.elements (rootAnchorRestriction selected) at actual
        change selectionSize rest.elements (rootAnchorRestriction selected) = size - 1 ↔
          selectionSize vertices.elements selected.val = size
        omega)
    have count := bijection_listing_length (rawAnchorSizedSubsetListing vertices anchor size)
      (subsetSizeListing rest (size - 1)) labels.forward labels.backward labels.left_inverse labels.right_inverse
    have subsets := finite_subset_size_count rest (size - 1)
    rw [cardinality_from_listing _ (subsetSizeListing rest (size - 1))] at subsets
    have restSize := split_root_complement_size vertices anchor
    have complement := binomial_complement (vertices.elements.length - 1) (size - 1) (by omega)
    have index : vertices.elements.length - 1 - (size - 1) = vertices.elements.length - size := by omega
    rw [index] at complement
    exact count.trans (subsets.trans (by rw [restSize]; exact complement.symm))

abbrev RawAnchorPermutationCut (V : Type u) (anchor : V) :=
  Sigma (fun permutation : LabelIso V V => AnchoredInvariantSelection permutation anchor)

noncomputable def rawAnchorPermutationCutListing (vertices : FiniteListing V) (anchor : V) :
    FiniteListing (RawAnchorPermutationCut V anchor) :=
  sigmaListing (labelIsoListing vertices) (fun permutation => anchoredInvariantSelectionListing vertices permutation anchor)

noncomputable def rawAnchorSplitProfileTag (vertices : FiniteListing V) {anchor : V}
    (data : RawAnchorPermutationCut V anchor) : SccSourceSplitProfile vertices.elements.length :=
  sccSourceSplitProfileTag vertices ⟨data.fst, data.snd.val⟩

noncomputable def rawAnchorSplitProfileFiberLabels (vertices : FiniteListing V) (anchor : V)
    (profile : SccSourceSplitProfile vertices.elements.length) :
    LabelIso (TagFiber (rawAnchorSplitProfileTag vertices (anchor := anchor)) profile)
      (Sigma (fun selected : RawAnchorSizedSubset vertices anchor profile.fst.val =>
        GgfCutProfilePermutation vertices selected.val.val
          (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
          (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst))) where
  forward source := by
    have exactProfile := (scc_source_split_profile_tag_iff vertices
      ⟨source.val.fst, source.val.snd.val⟩ profile).mp source.property
    exact ⟨⟨⟨source.val.snd.val.val, source.val.snd.property⟩, exactProfile.1⟩,
      ⟨⟨source.val.fst, source.val.snd.val.property⟩, exactProfile.2.1, exactProfile.2.2⟩⟩
  backward target := by
    let data : RawAnchorPermutationCut V anchor :=
      ⟨target.snd.val.val, ⟨ggfCutPermutationSelected target.snd.val, target.fst.val.property⟩⟩
    exact ⟨data, (scc_source_split_profile_tag_iff vertices ⟨data.fst, data.snd.val⟩ profile).mpr
      ⟨target.fst.property, target.snd.property.1, target.snd.property.2⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := rfl

theorem raw_anchor_split_profile_whole_fiber_count (vertices : FiniteListing V) (anchor : V)
    (profile : SccSourceSplitProfile vertices.elements.length) :
    (tagFiberListing (rawAnchorPermutationCutListing vertices anchor)
      (rawAnchorSplitProfileTag vertices) profile).elements.length =
      Binomial (vertices.elements.length - 1) (vertices.elements.length - profile.fst.val) *
        (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
          arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
            profile.snd.fst)) := by
  let left := cyclePartitionNumericProfile profile.fst.val profile.snd.snd
  let right := cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst
  let subsets := rawAnchorSizedSubsetListing vertices anchor profile.fst.val
  let target := sigmaListing subsets (fun selected =>
    ggfCutProfilePermutationListing vertices selected.val.val left right)
  let labels := rawAnchorSplitProfileFiberLabels vertices anchor profile
  have count := bijection_listing_length
    (tagFiberListing (rawAnchorPermutationCutListing vertices anchor) (rawAnchorSplitProfileTag vertices) profile)
    target labels.forward labels.backward labels.left_inverse labels.right_inverse
  have rows : (subsets.elements.map (fun selected =>
      (ggfCutProfilePermutationListing vertices selected.val.val left right).elements.length)) =
      subsets.elements.map (fun _ => arithmeticCycleClassWeight left * arithmeticCycleClassWeight right) := by
    apply List.map_congr_left
    intro selected _
    have first := (selection_size_listing vertices selected.val.val).trans selected.property
    have total := subset_and_complement_size vertices selected.val.val
    have last : (subtypeListing vertices (fun v => ¬ selected.val.val v)).elements.length =
        vertices.elements.length - profile.fst.val := by omega
    exact ggf_cut_profile_native_class_factor vertices selected.val.val left right
      (first.trans (cycle_partition_numeric_profile_weight _ _).symm)
      (last.trans (cycle_partition_numeric_profile_weight _ _).symm)
  refine count.trans ?_
  change (listSigma _ _).length = _
  rw [listSigma_length, rows, sum_map_constant]
  rw [raw_anchor_sized_subset_binomial vertices anchor profile.fst.val (by have h := profile.fst.isLt; omega)]

theorem raw_anchor_whole_split_profile_sum (vertices : FiniteListing V) (anchor : V)
    (value : SccSourceSplitProfile vertices.elements.length → Int) :
    ((rawAnchorPermutationCutListing vertices anchor).elements.map (fun data => value (rawAnchorSplitProfileTag vertices data))).sum =
      ((sccSourceSplitProfileListing vertices.elements.length).elements.map (fun profile => value profile *
        (Binomial (vertices.elements.length - 1) (vertices.elements.length - profile.fst.val) *
          (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
            arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
              profile.snd.fst)) : Nat))).sum := by
  let population := rawAnchorPermutationCutListing vertices anchor
  let tags := sccSourceSplitProfileListing vertices.elements.length
  let fibers := fun profile => tagFiberListing population (rawAnchorSplitProfileTag vertices) profile
  have moved := weighted_sum_relabel_integer population (sigmaListing tags fibers)
    (tagFiberCoordinates (rawAnchorSplitProfileTag vertices))
    (fun data => value (rawAnchorSplitProfileTag vertices data)) (fun data => value data.fst) (fun _ => rfl)
  have expanded := weighted_sigma_sum_integer tags fibers (fun data => value data.fst)
  refine moved.trans (expanded.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  change ((fibers profile).elements.map (fun _ => value profile)).sum = _
  rw [finite_listing_constant_integer, cardinality_from_listing _ (fibers profile),
    raw_anchor_split_profile_whole_fiber_count]

theorem raw_anchor_split_profile_whole_inventory (vertices : FiniteListing V) {anchor : V}
    (data : RawAnchorPermutationCut V anchor) :
    (numericCycleProfileSum
      (cyclePartitionNumericProfile (rawAnchorSplitProfileTag vertices data).fst.val
        (rawAnchorSplitProfileTag vertices data).snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - (rawAnchorSplitProfileTag vertices data).fst.val)
        (rawAnchorSplitProfileTag vertices data).snd.fst)).multiplicity =
      PermutationOrbitInventory vertices data.fst :=
  scc_source_split_profile_whole_inventory vertices ⟨data.fst, data.snd.val⟩

end ReducibleFlow.Formal

