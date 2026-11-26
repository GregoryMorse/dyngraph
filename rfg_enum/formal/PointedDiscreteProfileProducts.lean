module
public import PointedDiscreteStrongConvolution
public import SccSourceProfileConvolution

@[expose] public section

/-! Complete actual marked-discrete/Strong-pointed profile product, with
every original subset/permutation/class/Binomial factor and no cross arcs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def pointedStrongProfileFixedCount (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  actualStrongProfileCount loops profile * profile.multiplicity 1

noncomputable def pointedDiscreteProfileFixedSigned (loops : Bool) (profile : NumericCycleProfile) : Int :=
  -sccSourceProfileFixedSigned loops profile * (profile.multiplicity 1 : Int)

noncomputable def pointedDiscreteProfileSignedCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile : Int) * pointedDiscreteProfileFixedSigned loops profile

theorem pointed_strong_profile_whole_fixed_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation loops⟩ = pointedStrongProfileFixedCount loops profile := by
  rw [pointed_strong_fixed_graph_whole_count, actual_strong_profile_count_model vertices permutation loops profile inventory, inventory]
  rfl

theorem pointed_discrete_profile_whole_fixed_signed_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    pointedSccDiscreteSignedCount vertices permutation loops = pointedDiscreteProfileFixedSigned loops profile := by
  rw [pointed_discrete_whole_signed_inverse_factor, scc_source_profile_fixed_signed_count vertices permutation loops profile inventory, inventory]
  rfl

theorem pointed_strong_actual_profile_class_cell (loops : Bool) (row : Nat) (output : CyclePartition row) :
    actualPointedStrongCiProfileSeries loops row output =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile row output) *
        pointedStrongProfileFixedCount loops (cyclePartitionNumericProfile row output) : Nat) := by
  cases row with
  | zero =>
    have empty : (cyclePartitionNumericProfile 0 output).multiplicity 1 = 0 := by
      rw [← unrestricted_profile_word_multiplicity, ggf_actual_empty_profile_word]
      rfl
    unfold actualPointedStrongCiProfileSeries actualStrongCiProfileSeries pointedStrongProfileFixedCount
    rw [empty, Nat.mul_zero, Nat.mul_zero]
    simp only [ite_true, Int.zero_mul, Int.natCast_zero]
  | succ n =>
    unfold actualPointedStrongCiProfileSeries actualStrongCiProfileSeries actualStrongClassCoefficient pointedStrongProfileFixedCount
    simp only [Nat.add_one_ne_zero, ite_false, Int.natCast_mul, Int.mul_assoc]
    rfl

noncomputable def pointedStrongDiscreteProfileProductFixed (loops : Bool) (left right : NumericCycleProfile) : Int :=
  (pointedStrongProfileFixedCount loops left : Int) * sccSourceProfileFixedSigned loops right

noncomputable def pointedStrongDiscreteProfileProductCell (n : Nat) (loops : Bool) (left right : NumericCycleProfile) : Int :=
  (Binomial n (numericCycleProfileWeight left) * (arithmeticCycleClassWeight left * arithmeticCycleClassWeight right) : Nat) *
    pointedStrongDiscreteProfileProductFixed loops left right

noncomputable def pointedStrongDiscretePermutationCutWeight (vertices : FiniteListing V) (loops : Bool)
    (data : SccSourcePermutationCut V) : Int :=
  (finiteCardinality ⟨pointedStrongFixedGraphListing (subtypeListing vertices data.snd.val)
    (invariantSubsetPermutation data.fst data.snd) loops⟩ : Int) *
  sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ data.snd.val v))
    (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd)) loops

theorem pointed_strong_discrete_actual_split_signed_weight (vertices : FiniteListing V) (loops : Bool)
    (data : SccSourcePermutationCut V) :
    pointedStrongDiscretePermutationCutWeight vertices loops data = pointedStrongDiscreteProfileProductFixed loops
      (cyclePartitionNumericProfile (sccSourceSplitProfileTag vertices data).fst.val (sccSourceSplitProfileTag vertices data).snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - (sccSourceSplitProfileTag vertices data).fst.val)
        (sccSourceSplitProfileTag vertices data).snd.fst) := by
  let profile := sccSourceSplitProfileTag vertices data
  have exactProfile := (scc_source_split_profile_tag_iff vertices data profile).mp rfl
  unfold pointedStrongDiscretePermutationCutWeight pointedStrongDiscreteProfileProductFixed
  rw [pointed_strong_profile_whole_fixed_count (subtypeListing vertices data.snd.val)
    (invariantSubsetPermutation data.fst data.snd) loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) exactProfile.2.1,
    scc_source_profile_fixed_signed_count (subtypeListing vertices (fun v => ¬ data.snd.val v))
    (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd)) loops
    (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) exactProfile.2.2]

theorem pointed_discrete_ci_profile_convolution_split_sum (vertices : FiniteListing V) (loops : Bool) (key : List Nat) :
    ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops) vertices.elements.length key =
      ((sccSourceSplitProfileListing vertices.elements.length).elements.map (fun profile =>
        if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
          pointedStrongDiscreteProfileProductCell vertices.elements.length loops
            (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
            (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)
        else 0)).sum := by
  classical
  let weight := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      pointedStrongDiscreteProfileProductCell vertices.elements.length loops
        (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  have expanded := weighted_sigma_sum_integer (finListing (vertices.elements.length + 1))
    (fun i => productListing (oeisArithmeticCyclePartitionListing (vertices.elements.length - i.val))
      (oeisArithmeticCyclePartitionListing i.val)) weight
  symm
  refine expanded.trans ?_
  unfold ciProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro right _
  apply congrArg List.sum
  apply List.map_congr_left
  intro left _
  unfold weight pointedStrongDiscreteProfileProductCell pointedStrongDiscreteProfileProductFixed sccSourceSignedProfileSeries sccSourceProfileSignedCell
  dsimp only
  rw [pointed_strong_actual_profile_class_cell, cycle_partition_numeric_profile_weight]
  split
  · simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · rfl

end ReducibleFlow.Formal

