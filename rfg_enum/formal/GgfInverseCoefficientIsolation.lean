module
public import GgfSourceInverseUniqueness
public import NumericCycleVectorComplements
public import StandaloneLabeledCfgOperatorModels

@[expose] public section

/-! The full signed GGF product is commutative at every tuple key.
Its literal i=0 head isolates the later coefficient, leaving exactly
the NEGATIVE i=1..n inverse row used by the executable source. -/
namespace ReducibleFlow.Formal

theorem ggf_source_cross_comm (left right : List Nat) :
    unrestrictedCycleCross left right = unrestrictedCycleCross right left := by
  unfold unrestrictedCycleCross
  rw [sum_map_exchange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  apply congrArg List.sum
  exact List.map_congr_left (fun a _ => Nat.gcd_comm a b)

theorem ggf_source_sorted_concat_comm (left right : List Nat) :
    sortedMassList (left ++ right) = sortedMassList (right ++ left) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (sorted_mass_list_ordered _)
    ((sorted_mass_list_permutation _).trans (List.perm_append_comm.trans (sorted_mass_list_permutation _).symm))

theorem ggf_signed_convolution_commutative (left right : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfSignedConvolution left right n key = ggfSignedConvolution right left n key := by
  let swapped := fun i =>
    ((left.getD (n - i) []).map (fun leftEntry =>
      ((right.getD i []).map (fun rightEntry =>
        if sortedMassList (rightEntry.fst ++ leftEntry.fst) = key then
          leftEntry.snd * (Binomial n i : Int) * rightEntry.snd *
            (2 ^ unrestrictedCycleCross rightEntry.fst leftEntry.fst : Nat) else 0)).sum)).sum
  have reverse := standalone_cfg_prefix_reverse n swapped
  refine (show ggfSignedConvolution left right n key = IntPrefixSum (n + 1) (fun i => swapped (n - i)) from ?_).trans reverse
  unfold ggfSignedConvolution
  apply int_prefix_sum_congr
  intro i bounded
  have within : i ≤ n := by omega
  have back : n - (n - i) = i := by omega
  unfold swapped
  rw [back, sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftEntry _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightEntry _
  rw [ggf_source_sorted_concat_comm rightEntry.fst leftEntry.fst,
    ggf_source_cross_comm rightEntry.fst leftEntry.fst, binomial_complement n i within]
  split
  · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · rfl

theorem ggf_signed_convolution_inverse_isolation (blocks model : List GgfWordTable) (n : Nat) (key : List Nat)
    (unit : blocks.getD 0 [] = [([], 1)])
    (sorted : ∀ entry, entry ∈ model.getD (n + 1) [] → sortedMassList entry.fst = entry.fst) :
    ggfSignedConvolution blocks model (n + 1) key =
      weightedTableLookup (model.getD (n + 1) []) key - ggfSourceInverseCoefficient blocks model (n + 1) key := by
  unfold ggfSignedConvolution
  rw [int_prefix_sum_head]
  have head : ((model.getD (n + 1) []).map (fun rightEntry =>
      ((blocks.getD 0 []).map (fun leftEntry =>
        if sortedMassList (leftEntry.fst ++ rightEntry.fst) = key then
          rightEntry.snd * (Binomial (n + 1) 0 : Int) * leftEntry.snd *
            (2 ^ unrestrictedCycleCross leftEntry.fst rightEntry.fst : Nat) else 0)).sum)).sum =
      weightedTableLookup (model.getD (n + 1) []) key := by
    rw [unit]
    unfold weightedTableLookup weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
      binomial_zero_column, Int.natCast_one, Int.mul_one, unrestrictedCycleCross, Nat.pow_zero,
      List.map_nil, List.sum_nil]
    rw [sorted entry member]
    by_cases hit : entry.fst = key
    · rw [ite_eq_left hit, ite_eq_left hit, Int.mul_one, Int.add_zero]
    · rw [ite_eq_right hit, ite_eq_right hit, Int.mul_zero, Int.add_zero]
  change _ + _ = _
  have tail : IntPrefixSum (n + 1) (fun i =>
      ((model.getD (n + 1 - (i + 1)) []).map (fun rightEntry =>
        ((blocks.getD (i + 1) []).map (fun leftEntry =>
          if sortedMassList (leftEntry.fst ++ rightEntry.fst) = key then
            rightEntry.snd * (Binomial (n + 1) (i + 1) : Int) * leftEntry.snd *
              (2 ^ unrestrictedCycleCross leftEntry.fst rightEntry.fst : Nat) else 0)).sum)).sum) =
      -ggfSourceInverseCoefficient blocks model (n + 1) key := by
    unfold ggfSourceInverseCoefficient
    rw [Int.neg_neg]
  rw [Nat.sub_zero, head, tail]
  omega

theorem ggf_unit_product_forces_inverse_recurrence (blocks model : List GgfWordTable) (n : Nat) (key : List Nat)
    (unit : blocks.getD 0 [] = [([], 1)])
    (sorted : ∀ entry, entry ∈ model.getD (n + 1) [] → sortedMassList entry.fst = entry.fst)
    (product : ggfSignedConvolution model blocks (n + 1) key = 0) :
    weightedTableLookup (model.getD (n + 1) []) key = ggfSourceInverseCoefficient blocks model (n + 1) key := by
  rw [ggf_signed_convolution_commutative, ggf_signed_convolution_inverse_isolation blocks model n key unit sorted] at product
  omega

end ReducibleFlow.Formal

