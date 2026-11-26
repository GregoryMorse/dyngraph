module
public import SccSourceProfileCoordinates

@[expose] public section

/-! The complete GGF coefficient of the ACTUAL signed SCC-discrete
family and unrestricted graphs, regrouping every whole permutation and
invariant subset by its exact source profiles. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem scc_source_whole_split_profile_sum (vertices : FiniteListing V)
    (value : SccSourceSplitProfile vertices.elements.length → Int) :
    ((sccSourcePermutationCutListing vertices).elements.map (fun data => value (sccSourceSplitProfileTag vertices data))).sum =
      ((sccSourceSplitProfileListing vertices.elements.length).elements.map (fun profile => value profile *
        (Binomial vertices.elements.length profile.fst.val *
          (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
            arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
              profile.snd.fst)) : Nat))).sum := by
  let population := sccSourcePermutationCutListing vertices
  let tags := sccSourceSplitProfileListing vertices.elements.length
  let fibers := fun profile => tagFiberListing population (sccSourceSplitProfileTag vertices) profile
  have moved := weighted_sum_relabel_integer population (sigmaListing tags fibers)
    (tagFiberCoordinates (sccSourceSplitProfileTag vertices))
    (fun data => value (sccSourceSplitProfileTag vertices data)) (fun data => value data.fst) (fun _ => rfl)
  have expanded := weighted_sigma_sum_integer tags fibers (fun data => value data.fst)
  refine moved.trans (expanded.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro profile _
  change ((fibers profile).elements.map (fun _ => value profile)).sum = _
  rw [finite_listing_constant_integer, cardinality_from_listing _ (fibers profile),
    scc_source_split_profile_whole_fiber_count]

noncomputable def sccSourcePermutationCutSignedWeight (vertices : FiniteListing V) (loops : Bool)
    (data : SccSourcePermutationCut V) : Int :=
  ((rootedGraphInvariantListing vertices
    (GgfCutFamily data.snd.val (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops)) data.fst).elements.map
    (fun graph => sccSourceSelectedGraphSign vertices data.fst loops ⟨data.snd, graph⟩)).sum

theorem scc_source_actual_split_signed_weight (vertices : FiniteListing V) (loops : Bool)
    (data : SccSourcePermutationCut V) :
    sccSourcePermutationCutSignedWeight vertices loops data = sccSourceProfileProductFixed loops
      (cyclePartitionNumericProfile (sccSourceSplitProfileTag vertices data).fst.val
        (sccSourceSplitProfileTag vertices data).snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - (sccSourceSplitProfileTag vertices data).fst.val)
        (sccSourceSplitProfileTag vertices data).snd.fst) := by
  let profile := sccSourceSplitProfileTag vertices data
  have exactProfile := (scc_source_split_profile_tag_iff vertices data profile).mp rfl
  let permutation : GgfCutProfilePermutation vertices data.snd.val
      (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) :=
    ⟨⟨data.fst, data.snd.property⟩, exactProfile.2.1, exactProfile.2.2⟩
  exact scc_source_profile_fixed_signed_product vertices data.snd.val loops _ _ permutation

theorem scc_source_profile_convolution_split_sum (vertices : FiniteListing V) (loops : Bool) (key : List Nat) :
    ggfProfileConvolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      vertices.elements.length key =
      ((sccSourceSplitProfileListing vertices.elements.length).elements.map (fun profile =>
        if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
              profile.snd.fst)) = key then
          sccSourceProfileProductCell vertices.elements.length loops
            (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
            (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)
        else 0)).sum := by
  let weight := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      sccSourceProfileProductCell vertices.elements.length loops
        (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  have expanded := weighted_sigma_sum_integer (finListing (vertices.elements.length + 1))
    (fun i => productListing (oeisArithmeticCyclePartitionListing (vertices.elements.length - i.val))
      (oeisArithmeticCyclePartitionListing i.val)) weight
  symm
  refine expanded.trans ?_
  unfold ggfProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [weighted_product_sum_integer]
  unfold weight sccSourceProfileProductCell sccSourceSignedProfileSeries ggfUnrestrictedProfileSeries
  dsimp only
  simp only [cycle_partition_numeric_profile_weight, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]


theorem scc_source_profile_convolution_actual_population (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ggfProfileConvolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      vertices.elements.length (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      ((sccSourcePermutationCutListing vertices).elements.map (fun data =>
        @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
          (sccSourcePermutationCutSignedWeight vertices loops data) 0)).sum := by
  classical
  let key := unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)
  let value := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      sccSourceProfileProductFixed loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  let merged := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      sccSourceProfileProductCell vertices.elements.length loops
        (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  have contributions : ∀ profile, merged profile = value profile *
      (Binomial vertices.elements.length profile.fst.val *
        (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
          arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
            profile.snd.fst)) : Nat) := by
    intro profile
    unfold merged value
    split
    · unfold sccSourceProfileProductCell sccSourceProfileProductFixed sccSourceProfileSignedCell unrestrictedGraphCICell
      rw [cycle_partition_numeric_profile_weight]
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    · exact (Int.zero_mul _).symm
  have rows := congrArg List.sum (List.map_congr_left
    (l := (sccSourceSplitProfileListing vertices.elements.length).elements) (fun profile _ => contributions profile))
  have grouped := scc_source_whole_split_profile_sum vertices value
  refine (scc_source_profile_convolution_split_sum vertices loops key).trans (rows.trans (grouped.symm.trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  let profile := sccSourceSplitProfileTag vertices data
  have guard : sortedMassList
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key ↔
      PermutationOrbitInventory vertices data.fst = output.val := by
    rw [ggf_source_profile_column_iff]
    exact (congrArg (fun inventory => inventory = output.val) (scc_source_split_profile_whole_inventory vertices data)) ▸ Iff.rfl
  unfold value
  by_cases hit : PermutationOrbitInventory vertices data.fst = output.val
  · rw [ite_eq_left hit, ite_eq_left (guard.mpr hit)]
    exact (scc_source_actual_split_signed_weight vertices loops data).symm
  · rw [ite_eq_right hit, ite_eq_right (fun equal => hit (guard.mp equal))]

theorem scc_source_complete_profile_inverse_unit (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ggfProfileConvolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      vertices.elements.length (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      if vertices.elements.length = 0 then 1 else 0 := by
  classical
  rw [scc_source_profile_convolution_actual_population]
  have expanded := weighted_sigma_sum_integer (labelIsoListing vertices)
    (fun permutation => invariantPredicateListing vertices permutation)
    (fun data => if PermutationOrbitInventory vertices data.fst = output.val then
      sccSourcePermutationCutSignedWeight vertices loops data else 0)
  have rows : ∀ permutation : LabelIso V V,
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        if PermutationOrbitInventory vertices permutation = output.val then
          sccSourcePermutationCutSignedWeight vertices loops ⟨permutation, selected⟩ else 0)).sum =
        if PermutationOrbitInventory vertices permutation = output.val then
          (if vertices.elements.length = 0 then 1 else 0) else 0 := by
    intro permutation
    by_cases hit : PermutationOrbitInventory vertices permutation = output.val
    · simp only [hit, ↓reduceIte]
      have unit := scc_source_whole_selected_population_unit vertices permutation loops
      unfold sccSourceSelectedGraphPopulationListing at unit
      rw [weighted_sigma_sum_integer] at unit
      exact unit
    · simp only [hit, ↓reduceIte]
      exact sum_map_zero_integer _
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (labelIsoListing vertices).elements) (fun permutation _ => rows permutation))
  refine expanded.trans (uniform.trans ?_)
  by_cases empty : vertices.elements.length = 0
  · rw [ite_eq_left empty]
    have same : ∀ permutation : LabelIso V V, PermutationOrbitInventory vertices permutation = output.val := by
      intro permutation
      let actual := actualCyclePartition vertices permutation
      funext length
      change actual.val length = output.val length
      by_cases zero : length = 0
      · subst length
        exact actual.property.1.trans output.property.1.symm
      · have beyond : vertices.elements.length < length := by omega
        exact (actual.property.2.1 length beyond).trans (output.property.2.1 length beyond).symm
    have ones : ((labelIsoListing vertices).elements.map (fun permutation =>
        if PermutationOrbitInventory vertices permutation = output.val then (1 : Int) else 0)).sum =
        ((labelIsoListing vertices).elements.map (fun _ => (1 : Int))).sum :=
      congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
        (fun permutation _ => ite_eq_left (same permutation)))
    exact ones.trans (by
      rw [finite_listing_constant_integer, cardinality_from_listing _ (labelIsoListing vertices),
        label_iso_listing_factorial, empty]
      rfl)
  · rw [ite_eq_right empty]
    have zeros : ((labelIsoListing vertices).elements.map (fun permutation =>
        if PermutationOrbitInventory vertices permutation = output.val then (0 : Int) else 0)).sum =
        ((labelIsoListing vertices).elements.map (fun _ => (0 : Int))).sum :=
      congrArg List.sum (List.map_congr_left (l := (labelIsoListing vertices).elements)
        (fun permutation _ => by split <;> rfl))
    exact zeros.trans (sum_map_zero_integer _)


theorem scc_source_complete_profile_inverse_unit_fin (loops : Bool) (n : Nat) (output : CyclePartition n) :
    ggfProfileConvolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      n (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)) =
      if n = 0 then 1 else 0 := by
  have unit := scc_source_complete_profile_inverse_unit (finListing n) loops
    (sccSourceReindexPartition (fin_listing_length n).symm output)
  have words := ggf_profile_word_inventory_equal
    (cyclePartitionNumericProfile (finListing n).elements.length
      (sccSourceReindexPartition (fin_listing_length n).symm output))
    (cyclePartitionNumericProfile n output) rfl
  rw [words, fin_listing_length] at unit
  exact unit

theorem scc_source_multiply_actual_unit_export (loops : Bool) (leftBound rightBound n : Nat)
    (bounded : n < min leftBound rightBound) (output : CyclePartition n) :
    ggfDictionaryLookup ((ggfSourceMultiply (ggfProfileLevels (sccSourceSignedProfileSeries loops) leftBound)
      (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) rightBound)).getD n [])
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)) =
      if n = 0 then 1 else 0 :=
  (ggf_complete_profile_source_export (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
    leftBound rightBound n bounded _).trans (scc_source_complete_profile_inverse_unit_fin loops n output)

end ReducibleFlow.Formal


