module
public import SingleOrbitRawProfileModels
public import GgfCycleProfileColumns

@[expose] public section

/-! Entire raw cycle-index coefficient identity for the actual signed
Strong SET family, retaining the physical anchor and all merged keys. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def rawStrongProfileConvolution (loops : Bool) (n : Nat) (key : List Nat) : Int := by
  classical
  exact ((sccSourceSplitProfileListing n).elements.map (fun profile =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst)) = key then
      rawStrongAnchorProfileProductCell n loops
        (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst)
    else 0)).sum

theorem raw_strong_profile_convolution_actual_population (vertices : FiniteListing V) (anchor : V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    rawStrongProfileConvolution loops vertices.elements.length
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      ((rawAnchorPermutationCutListing vertices anchor).elements.map (fun data =>
        @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
          (rawStrongAnchorCutWeight vertices loops data) 0)).sum := by
  classical
  let key := unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)
  let value := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
          profile.snd.fst)) = key then
      rawStrongAnchorProfileFixed loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  let merged := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
          profile.snd.fst)) = key then
      rawStrongAnchorProfileProductCell vertices.elements.length loops
        (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  have contributions (profile : SccSourceSplitProfile vertices.elements.length) :
      merged profile = value profile *
        (Binomial (vertices.elements.length - 1) (vertices.elements.length - profile.fst.val) *
          (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
            arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
              profile.snd.fst)) : Nat) := by
    unfold merged value
    split
    · rw [raw_strong_anchor_profile_product_full_scale, cycle_partition_numeric_profile_weight]
    · exact (Int.zero_mul _).symm
  have rows := congrArg List.sum (List.map_congr_left
    (l := (sccSourceSplitProfileListing vertices.elements.length).elements) (fun profile _ => contributions profile))
  have grouped := raw_anchor_whole_split_profile_sum vertices anchor value
  change ((sccSourceSplitProfileListing vertices.elements.length).elements.map merged).sum = _
  refine rows.trans (grouped.symm.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  let profile := rawAnchorSplitProfileTag vertices data
  have guard : sortedMassList
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
          profile.snd.fst)) = key ↔ PermutationOrbitInventory vertices data.fst = output.val := by
    rw [ggf_source_profile_column_iff]
    exact (congrArg (fun inventory => inventory = output.val)
      (raw_anchor_split_profile_whole_inventory vertices data)) ▸ Iff.rfl
  unfold value
  by_cases hit : PermutationOrbitInventory vertices data.fst = output.val
  · rw [ite_eq_left hit, ite_eq_left (guard.mpr hit)]
    exact (raw_strong_anchor_actual_profile_weight vertices loops data).symm
  · rw [ite_eq_right hit, ite_eq_right (fun equal => hit (guard.mp equal))]

theorem raw_strong_whole_permutation_anchor_sum (vertices : FiniteListing V) (anchor : V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((rawAnchorPermutationCutListing vertices anchor).elements.map (fun data =>
      @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
        (rawStrongAnchorCutWeight vertices loops data) 0)).sum =
      ((labelIsoListing vertices).elements.map (fun permutation =>
        @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
          (sccSourceDiscreteSignedCount vertices permutation loops) 0)).sum := by
  classical
  have expanded := weighted_sigma_sum_integer (labelIsoListing vertices)
    (fun permutation => anchoredInvariantSelectionListing vertices permutation anchor)
    (fun data : RawAnchorPermutationCut V anchor =>
      if PermutationOrbitInventory vertices data.fst = output.val then rawStrongAnchorCutWeight vertices loops data else 0)
  refine expanded.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro permutation _
  by_cases hit : PermutationOrbitInventory vertices permutation = output.val
  · simp only [hit, ↓reduceIte]
    exact (strong_set_anchor_whole_signed_convolution vertices permutation anchor loops).symm
  · simp only [hit, ↓reduceIte]
    exact sum_map_zero_integer _

theorem raw_strong_profile_whole_signed_coefficient (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
        (sccSourceDiscreteSignedCount vertices permutation loops) 0)).sum =
      sccSourceProfileSignedCell loops (cyclePartitionNumericProfile vertices.elements.length output) := by
  classical
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => sccSourceDiscreteSignedCount vertices permutation loops)
  have original := scc_source_profile_whole_signed_class vertices loops profile
    (cycle_partition_numeric_profile_weight vertices.elements.length output).symm
  have expanded := weighted_sigma_sum_integer permutations
    (fun permutation => rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation.val)
    (fun data => AlternatingSign (sccSourceGraphOrbitCount vertices data.fst.val data.snd.val.val data.snd.property))
  exact filtered.symm.trans (expanded.symm.trans original)

theorem raw_strong_actual_profile_identity (vertices : FiniteListing V) (anchor : V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    sccSourceProfileSignedCell loops (cyclePartitionNumericProfile vertices.elements.length output) =
      rawStrongProfileConvolution loops vertices.elements.length
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) :=
  (raw_strong_profile_whole_signed_coefficient vertices loops output).symm.trans
    ((raw_strong_whole_permutation_anchor_sum vertices anchor loops output).symm.trans
      (raw_strong_profile_convolution_actual_population vertices anchor loops output).symm)

theorem raw_strong_actual_numeric_profile_identity (loops : Bool) (n : Nat) (positive : 0 < n)
    (output : CyclePartition n) :
    sccSourceProfileSignedCell loops (cyclePartitionNumericProfile n output) =
      rawStrongProfileConvolution loops n (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)) := by
  have actual (m : Nat) (size : (finListing n).elements.length = m) (partition : CyclePartition m) :
      sccSourceProfileSignedCell loops (cyclePartitionNumericProfile m partition) =
        rawStrongProfileConvolution loops m (unrestrictedCycleProfileWord (cyclePartitionNumericProfile m partition)) := by
    cases size
    exact raw_strong_actual_profile_identity (finListing n) ⟨0, positive⟩ loops partition
  exact actual n (fin_listing_length n) output

end ReducibleFlow.Formal

