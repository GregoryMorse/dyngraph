module
public import PrimitiveLogSourceSteps
public import GgfInverseCoefficientIsolation

@[expose] public section

/-! Full raw coefficient product and exact unit/empty endpoint isolation.
The remaining coefficient is precisely the literal source row recurrence. -/
namespace ReducibleFlow.Formal

def primitiveLogSignedConvolution (input previous : List GgfWordTable) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum (n + 1) (fun i =>
    ((previous.getD (n - i) []).map (fun old =>
      ((input.getD i []).map (fun added =>
        if sortedMassList (added.fst ++ old.fst) = key then
          old.snd * (Binomial (n - 1) i : Int) * added.snd else 0)).sum)).sum)

theorem primitive_log_signed_unit_isolation (input previous : List GgfWordTable) (n : Nat) (key : List Nat)
    (unit : input.getD 0 [] = [([], 1)]) (empty : previous.getD 0 [] = [([], 0)])
    (sorted : ∀ entry, entry ∈ previous.getD (n + 1) [] → sortedMassList entry.fst = entry.fst) :
    primitiveLogSignedConvolution input previous (n + 1) key =
      weightedTableLookup (previous.getD (n + 1) []) key +
        IntPrefixSum n (fun index =>
          ((previous.getD (n + 1 - (index + 1)) []).map (fun old =>
            ((input.getD (index + 1) []).map (fun added =>
              if sortedMassList (added.fst ++ old.fst) = key then
                old.snd * (Binomial n (index + 1) : Int) * added.snd else 0)).sum)).sum) := by
  unfold primitiveLogSignedConvolution
  rw [int_prefix_sum_head, int_prefix_sum_succ]
  have head : ((previous.getD (n + 1) []).map (fun old =>
      ((input.getD 0 []).map (fun added =>
        if sortedMassList (added.fst ++ old.fst) = key then
          old.snd * (Binomial n 0 : Int) * added.snd else 0)).sum)).sum =
      weightedTableLookup (previous.getD (n + 1) []) key := by
    rw [unit]
    unfold weightedTableLookup weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro old member
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
      binomial_zero_column, Int.natCast_one, Int.mul_one, Int.add_zero]
    rw [sorted old member]
    by_cases hit : old.fst = key
    · rw [ite_eq_left hit, ite_eq_left hit, Int.mul_one]
    · rw [ite_eq_right hit, ite_eq_right hit, Int.mul_zero]
  have last : ((previous.getD 0 []).map (fun old =>
      ((input.getD (n + 1) []).map (fun added =>
        if sortedMassList (added.fst ++ old.fst) = key then
          old.snd * (Binomial n (n + 1) : Int) * added.snd else 0)).sum)).sum = 0 := by
    rw [empty]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.zero_mul,
      Int.add_zero, ite_self]
    exact sum_map_zero_integer _
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self]
  rw [head, last, Int.add_zero]

theorem primitive_log_product_forces_source_recurrence (input previous : List GgfWordTable) (n : Nat) (key : List Nat)
    (unit : input.getD 0 [] = [([], 1)]) (empty : previous.getD 0 [] = [([], 0)])
    (sorted : ∀ entry, entry ∈ previous.getD (n + 1) [] → sortedMassList entry.fst = entry.fst)
    (product : primitiveLogSignedConvolution input previous (n + 1) key =
      weightedTableLookup (input.getD (n + 1) []) key) :
    weightedTableLookup (previous.getD (n + 1) []) key = primitiveLogSourceCoefficient input previous (n + 1) key := by
  rw [primitive_log_signed_unit_isolation input previous n key unit empty sorted] at product
  unfold primitiveLogSourceCoefficient
  rw [Nat.add_sub_cancel]
  omega

end ReducibleFlow.Formal

