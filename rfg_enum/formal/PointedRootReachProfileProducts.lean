module
public import PointedRootReachRelabeling

@[expose] public section

/-! Complete pointed-discrete/unrestricted/cross graph product and full
actual subset/permutation/class regrouping, all orders and both loops. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def pointedDiscreteProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun n partition => pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile n partition)

noncomputable def pointedRootReachProfileProductFixed (loops : Bool) (left right : NumericCycleProfile) : Int :=
  -sccSourceProfileProductFixed loops left right * (left.multiplicity 1 : Int)

noncomputable def pointedRootReachProfileProductCell (n : Nat) (loops : Bool) (left right : NumericCycleProfile) : Int :=
  (Binomial n (numericCycleProfileWeight left) : Int) * pointedDiscreteProfileSignedCell loops left *
    (unrestrictedGraphCICell loops right : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right) : Nat)

noncomputable def pointedRootReachPermutationCutWeight (vertices : FiniteListing V) (loops : Bool)
    (data : SccSourcePermutationCut V) : Int :=
  pointedSccDiscreteSignedCount (subtypeListing vertices data.snd.val)
    (invariantSubsetPermutation data.fst data.snd) loops *
    ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ data.snd.val v)) (sccSourceLoopFamily loops)
      (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd))).elements.length : Int) *
    ((invariantBipartiteEdgeListing (subtypeListing vertices data.snd.val) (subtypeListing vertices (fun v => ¬ data.snd.val v))
      (invariantSubsetPermutation data.fst data.snd)
      (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd))).elements.length : Int)

theorem pointed_root_reach_actual_split_signed_weight (vertices : FiniteListing V) (loops : Bool)
    (data : SccSourcePermutationCut V) :
    pointedRootReachPermutationCutWeight vertices loops data = pointedRootReachProfileProductFixed loops
      (cyclePartitionNumericProfile (sccSourceSplitProfileTag vertices data).fst.val (sccSourceSplitProfileTag vertices data).snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - (sccSourceSplitProfileTag vertices data).fst.val)
        (sccSourceSplitProfileTag vertices data).snd.fst) := by
  let profile := sccSourceSplitProfileTag vertices data
  have exactProfile := (scc_source_split_profile_tag_iff vertices data profile).mp rfl
  have unpointed := scc_source_actual_split_signed_weight vertices loops data
  unfold sccSourcePermutationCutSignedWeight at unpointed
  rw [scc_source_selected_whole_signed_product] at unpointed
  unfold pointedRootReachPermutationCutWeight pointedRootReachProfileProductFixed
  rw [pointed_discrete_whole_signed_inverse_factor, exactProfile.2.1]
  calc
    _ = -(sccSourceDiscreteSignedCount (subtypeListing vertices data.snd.val)
      (invariantSubsetPermutation data.fst data.snd) loops *
      ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ data.snd.val v)) (sccSourceLoopFamily loops)
        (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd))).elements.length : Int) *
      ((invariantBipartiteEdgeListing (subtypeListing vertices data.snd.val) (subtypeListing vertices (fun v => ¬ data.snd.val v))
        (invariantSubsetPermutation data.fst data.snd)
        (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd))).elements.length : Int)) *
      ((cyclePartitionNumericProfile profile.fst.val profile.snd.snd).multiplicity 1 : Int) := by
        simp only [cyclePartitionNumericProfile, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = _ := congrArg (fun x : Int => -x * ((cyclePartitionNumericProfile profile.fst.val profile.snd.snd).multiplicity 1 : Int)) unpointed

theorem pointed_root_reach_profile_convolution_split_sum (vertices : FiniteListing V) (loops : Bool) (key : List Nat) :
    ggfProfileConvolution (pointedDiscreteProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      vertices.elements.length key =
      ((sccSourceSplitProfileListing vertices.elements.length).elements.map (fun profile =>
        if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
              profile.snd.fst)) = key then
          pointedRootReachProfileProductCell vertices.elements.length loops
            (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
            (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)
        else 0)).sum := by
  let weight := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      pointedRootReachProfileProductCell vertices.elements.length loops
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
  unfold weight pointedRootReachProfileProductCell pointedDiscreteProfileSeries ggfUnrestrictedProfileSeries
  dsimp only
  simp only [cycle_partition_numeric_profile_weight, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]


theorem pointed_root_reach_profile_convolution_actual_population (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ggfProfileConvolution (pointedDiscreteProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      vertices.elements.length (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      ((sccSourcePermutationCutListing vertices).elements.map (fun data =>
        @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
          (pointedRootReachPermutationCutWeight vertices loops data) 0)).sum := by
  classical
  let key := unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)
  let value := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      pointedRootReachProfileProductFixed loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  let merged := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      pointedRootReachProfileProductCell vertices.elements.length loops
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
    · unfold pointedRootReachProfileProductCell pointedRootReachProfileProductFixed pointedDiscreteProfileSignedCell pointedDiscreteProfileFixedSigned sccSourceProfileProductFixed unrestrictedGraphCICell
      rw [cycle_partition_numeric_profile_weight]
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.mul_neg, Int.neg_mul]
    · exact (Int.zero_mul _).symm
  have rows := congrArg List.sum (List.map_congr_left
    (l := (sccSourceSplitProfileListing vertices.elements.length).elements) (fun profile _ => contributions profile))
  have grouped := scc_source_whole_split_profile_sum vertices value
  refine (pointed_root_reach_profile_convolution_split_sum vertices loops key).trans (rows.trans (grouped.symm.trans ?_))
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
    exact (pointed_root_reach_actual_split_signed_weight vertices loops data).symm
  · rw [ite_eq_right hit, ite_eq_right (fun equal => hit (guard.mp equal))]

end ReducibleFlow.Formal

