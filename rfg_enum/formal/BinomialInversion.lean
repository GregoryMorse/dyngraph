module
public import BinomialKernel

@[expose] public section

namespace ReducibleFlow.Formal

def IntBinomialTransform (m : Nat) (weight : Nat → Int) (s : Nat) : Int :=
  IntPrefixSum (m + 1) (fun j => (Binomial j s : Int) * weight j)

theorem alternating_sign_sub (s j : Nat) (bounded : j ≤ s) :
    AlternatingSign (s - j) = AlternatingSign (s + j) := by
  have split := alternating_sign_add (s - j) j
  rw [Nat.sub_add_cancel bounded] at split
  symm
  rw [alternating_sign_add, split, Int.mul_assoc, alternating_sign_square, Int.mul_one]

theorem alternating_binomial_sub (s j : Nat) :
    AlternatingSign (s - j) * (Binomial s j : Int) =
      AlternatingSign (s + j) * (Binomial s j : Int) := by
  by_cases bounded : j ≤ s
  · rw [alternating_sign_sub s j bounded]
  · rw [binomial_above s j (by omega), Int.natCast_zero, Int.mul_zero, Int.mul_zero]

/-- Finite signed inversion for an arbitrary integer-valued population.
Both transforms have an explicit finite support bound. -/
theorem finite_binomial_inversion (m j : Nat) (bounded : j ≤ m) (weight : Nat → Int) :
    IntPrefixSum (m + 1) (fun s => AlternatingSign (s - j) * (Binomial s j : Int) *
      IntBinomialTransform m weight s) = weight j := by
  have distribute : (fun s => AlternatingSign (s - j) * (Binomial s j : Int) *
      IntBinomialTransform m weight s) =
      (fun s => IntPrefixSum (m + 1) (fun i =>
        (AlternatingSign (s + j) * (Binomial s j : Int) * (Binomial i s : Int)) * weight i)) := by
    funext s
    rw [alternating_binomial_sub, IntBinomialTransform, ← int_prefix_sum_mul_left]
    apply int_prefix_sum_congr
    intro i _
    exact (Int.mul_assoc _ _ _).symm
  rw [distribute, int_prefix_sum_exchange]
  have reduce : IntPrefixSum (m + 1) (fun i => IntPrefixSum (m + 1) (fun s =>
      (AlternatingSign (s + j) * (Binomial s j : Int) * (Binomial i s : Int)) * weight i)) =
      IntPrefixSum (m + 1) (fun i => if i = j then weight i else 0) := by
    apply int_prefix_sum_congr
    intro i within
    rw [int_prefix_sum_mul_right, binomial_inverse_kernel m i j (by omega)]
    by_cases same : i = j <;> simp only [same, ite_true, ite_false, Int.one_mul, Int.zero_mul]
  rw [reduce]
  exact int_prefix_sum_single (m + 1) j (by omega) weight

/-- The displayed inversion sum uses s=j,...,m. Its excluded prefix is
proved zero, not just removed by a computational convention. -/
theorem finite_binomial_inversion_range (m j : Nat) (bounded : j ≤ m) (weight : Nat → Int) :
    IntPrefixSum (m - j + 1) (fun t => AlternatingSign t * (Binomial (j + t) j : Int) *
      IntBinomialTransform m weight (j + t)) = weight j := by
  let term : Nat → Int := fun s => AlternatingSign (s - j) * (Binomial s j : Int) *
    IntBinomialTransform m weight s
  have before : IntPrefixSum j term = 0 := by
    have zeroTerms : (finListing j).elements.map (fun i => term i.val) = (finListing j).elements.map (fun _ => 0) := by
      apply List.map_congr_left
      intro i _
      simp only [term, binomial_above i.val j i.isLt, Int.natCast_zero, Int.mul_zero, Int.zero_mul]
    exact (congrArg List.sum zeroTerms).trans (sum_map_zero_integer _)
  have split := int_prefix_sum_split j (m - j + 1) term
  have length : j + (m - j + 1) = m + 1 := by omega
  rw [length, before, Int.zero_add] at split
  have inverse := finite_binomial_inversion m j bounded weight
  change IntPrefixSum (m + 1) term = weight j at inverse
  have pointwise : (fun t => term (j + t)) =
      (fun t => AlternatingSign t * (Binomial (j + t) j : Int) * IntBinomialTransform m weight (j + t)) := by
    funext t
    simp only [term, Nat.add_sub_cancel_left]
  rw [pointwise] at split
  exact split.symm.trans inverse

end ReducibleFlow.Formal

