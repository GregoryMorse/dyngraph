module
public import GgfSourceConvolution

@[expose] public section

/-! Complete profile series and actual _mul_ggf output selectors.
Every split and profile pair contributes to its exact merged column;
the unrestricted instance uses proved whole graph/permutation counts. -/
namespace ReducibleFlow.Formal

abbrev GgfProfileSeries := ∀ n : Nat, CyclePartition n → Int

def ggfProfileTable (series : GgfProfileSeries) (n : Nat) : GgfWordTable :=
  (oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
    (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition), series n partition))

def ggfProfileLevels (series : GgfProfileSeries) (bound : Nat) : List GgfWordTable :=
  List.ofFn (fun n : Fin bound => ggfProfileTable series n.val)

theorem ggf_profile_levels_length (series : GgfProfileSeries) (bound : Nat) :
    (ggfProfileLevels series bound).length = bound := List.length_ofFn

theorem ggf_profile_levels_getter (series : GgfProfileSeries) (bound n : Nat) (bounded : n < bound) :
    (ggfProfileLevels series bound).getD n [] = ggfProfileTable series n := by
  rw [← List.getElem_eq_getD (h := by rw [ggf_profile_levels_length]; exact bounded)]
  exact List.getElem_ofFn _

def ggfProfileConvolution (left right : GgfProfileSeries) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum (n + 1) (fun i =>
    ((oeisArithmeticCyclePartitionListing (n - i)).elements.map (fun rightPartition =>
      ((oeisArithmeticCyclePartitionListing i).elements.map (fun leftPartition =>
        if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile i leftPartition) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - i) rightPartition)) = key then
          right (n - i) rightPartition * (Binomial n i : Int) * left i leftPartition *
            (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (cyclePartitionNumericProfile i leftPartition))
              (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - i) rightPartition)) : Nat)
        else 0)).sum)).sum)

theorem ggf_complete_profile_source_export (left right : GgfProfileSeries) (leftBound rightBound n : Nat)
    (bounded : n < min leftBound rightBound) (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceMultiply (ggfProfileLevels left leftBound) (ggfProfileLevels right rightBound)).getD n []) key =
      ggfProfileConvolution left right n key := by
  rw [ggf_source_multiply_native_getter _ _ n (by simpa only [ggf_profile_levels_length] using bounded)]
  unfold ggfSignedConvolution ggfProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have first : i.val < leftBound := by have h := i.isLt; have bounds := Nat.min_le_left leftBound rightBound; omega
  have last : n - i.val < rightBound := by have bounds := Nat.min_le_right leftBound rightBound; omega
  dsimp only
  rw [ggf_profile_levels_getter left leftBound i.val first,
    ggf_profile_levels_getter right rightBound (n - i.val) last]
  unfold ggfProfileTable
  simp only [List.map_map, Function.comp_def]

def ggfUnrestrictedProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun n partition => unrestrictedGraphCICell loops (cyclePartitionNumericProfile n partition)

theorem ggf_unrestricted_merged_profile_count (leftLoops rightLoops : Bool) (n : Nat) (key : List Nat) :
    ggfProfileConvolution (ggfUnrestrictedProfileSeries leftLoops) (ggfUnrestrictedProfileSeries rightLoops) n key =
      IntPrefixSum (n + 1) (fun i =>
        ((oeisArithmeticCyclePartitionListing (n - i)).elements.map (fun rightPartition =>
          ((oeisArithmeticCyclePartitionListing i).elements.map (fun leftPartition =>
            if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile i leftPartition) ++
                unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - i) rightPartition)) = key then
              ((ggfUnrestrictedProfileProductListing (finListing n) leftLoops rightLoops
                (cyclePartitionNumericProfile i leftPartition)
                (cyclePartitionNumericProfile (n - i) rightPartition)).elements.length : Int)
            else 0)).sum)).sum) := by
  unfold ggfProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightPartition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftPartition _
  split
  · have size : (finListing n).elements.length =
        numericCycleProfileWeight (cyclePartitionNumericProfile i.val leftPartition) +
          numericCycleProfileWeight (cyclePartitionNumericProfile (n - i.val) rightPartition) := by
      rw [fin_listing_length, cycle_partition_numeric_profile_weight, cycle_partition_numeric_profile_weight]
      have within := i.isLt
      omega
    rw [ggf_unrestricted_profile_whole_product (finListing n) leftLoops rightLoops _ _ size]
    unfold ggfUnrestrictedProfileSeries ggfUnrestrictedProfileProductNative
    rw [fin_listing_length, cycle_partition_numeric_profile_weight]
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm]
  · rfl

end ReducibleFlow.Formal

