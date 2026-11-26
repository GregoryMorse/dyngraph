module
public import IntegerSums

@[expose] public section

namespace ReducibleFlow.Formal

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

theorem alternating_sign_zero : AlternatingSign 0 = 1 := by simp [AlternatingSign]

theorem alternating_sign_succ (n : Nat) : AlternatingSign (n + 1) = -AlternatingSign n := by
  simp only [AlternatingSign, Int.pow_succ, Int.mul_neg_one]

theorem alternating_sign_add (m n : Nat) :
    AlternatingSign (m + n) = AlternatingSign m * AlternatingSign n :=
  Int.pow_add _ _ _

theorem alternating_sign_square (n : Nat) : AlternatingSign n * AlternatingSign n = 1 := by
  induction n with
  | zero => simp [alternating_sign_zero]
  | succ n ih => rw [alternating_sign_succ, Int.neg_mul_neg, ih]

theorem binomial_above (n k : Nat) (above : n < k) : Binomial n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change Binomial n k + Binomial n (k + 1) = 0
      rw [ih k (by omega), ih (k + 1) (by omega)]

/-- The signed kernel of the two finite binomial transforms. -/
def BinomialKernel (n j : Nat) : Int :=
  IntPrefixSum (n + 1) (fun s => AlternatingSign s * (Binomial n s : Int) * (Binomial s j : Int))

theorem binomial_kernel_shift (n j : Nat) :
    IntPrefixSum (n + 1) (fun s => AlternatingSign (s + 1) *
      (Binomial n (s + 1) : Int) * (Binomial (s + 1) j : Int)) =
        BinomialKernel n j - (Binomial 0 j : Int) := by
  let weight : Nat → Int := fun s => AlternatingSign s * (Binomial n s : Int) * (Binomial s j : Int)
  have head := int_prefix_sum_head n weight
  have last := int_prefix_sum_succ n (fun s => weight (s + 1))
  have first : weight 0 = (Binomial 0 j : Int) := by
    simp [weight, alternating_sign_zero, binomial_zero_column]
  have final : weight (n + 1) = 0 := by
    simp [weight, binomial_above n (n + 1) (by omega)]
  change BinomialKernel n j = weight 0 + IntPrefixSum n (fun s => weight (s + 1)) at head
  rw [first] at head
  change IntPrefixSum (n + 1) (fun s => weight (s + 1)) = _
  rw [last, final]
  omega

theorem binomial_kernel_pascal (n j : Nat) :
    BinomialKernel (n + 1) j =
      -IntPrefixSum (n + 1) (fun s => AlternatingSign s *
        (Binomial n s : Int) * (Binomial (s + 1) j : Int)) + BinomialKernel n j := by
  let first : Nat → Int := fun s => AlternatingSign s * (Binomial n s : Int) * (Binomial (s + 1) j : Int)
  let second : Nat → Int := fun s => AlternatingSign (s + 1) *
    (Binomial n (s + 1) : Int) * (Binomial (s + 1) j : Int)
  have pointwise : (fun s => AlternatingSign (s + 1) *
      (Binomial (n + 1) (s + 1) : Int) * (Binomial (s + 1) j : Int)) =
      (fun s => -first s + second s) := by
    funext s
    simp only [first, second, Binomial, Int.natCast_add, Int.mul_add, Int.add_mul,
      alternating_sign_succ, Int.neg_mul]
  unfold BinomialKernel
  rw [int_prefix_sum_head]
  change (AlternatingSign 0 * (Binomial (n + 1) 0 : Int) * (Binomial 0 j : Int)) +
    IntPrefixSum (n + 1) (fun s => AlternatingSign (s + 1) *
      (Binomial (n + 1) (s + 1) : Int) * (Binomial (s + 1) j : Int)) = _
  rw [pointwise, int_prefix_sum_add, int_prefix_sum_neg]
  have shifted := binomial_kernel_shift n j
  change IntPrefixSum (n + 1) second = BinomialKernel n j - (Binomial 0 j : Int) at shifted
  rw [shifted]
  simp only [alternating_sign_zero, binomial_zero_column, Int.natCast_one, Int.one_mul]
  change (Binomial 0 j : Int) + (-IntPrefixSum (n + 1) first +
    (BinomialKernel n j - (Binomial 0 j : Int))) = -IntPrefixSum (n + 1) first + BinomialKernel n j
  omega

theorem binomial_kernel_zero_column (n : Nat) : BinomialKernel (n + 1) 0 = 0 := by
  rw [binomial_kernel_pascal]
  simp only [binomial_zero_column, Int.natCast_one, Int.mul_one]
  have column : BinomialKernel n 0 =
      IntPrefixSum (n + 1) (fun s => AlternatingSign s * (Binomial n s : Int)) := by
    unfold BinomialKernel
    simp only [binomial_zero_column, Int.natCast_one, Int.mul_one]
  rw [column]
  omega

theorem binomial_kernel_succ (n j : Nat) :
    BinomialKernel (n + 1) (j + 1) = -BinomialKernel n j := by
  rw [binomial_kernel_pascal]
  have pointwise : (fun s => AlternatingSign s *
      (Binomial n s : Int) * (Binomial (s + 1) (j + 1) : Int)) =
      (fun s => AlternatingSign s * (Binomial n s : Int) * (Binomial s j : Int) +
        AlternatingSign s * (Binomial n s : Int) * (Binomial s (j + 1) : Int)) := by
    funext s
    simp only [Binomial, Int.natCast_add, Int.mul_add]
  rw [pointwise, int_prefix_sum_add]
  change -(BinomialKernel n j + BinomialKernel n (j + 1)) + BinomialKernel n (j + 1) = -BinomialKernel n j
  omega

/-- Exact all-size cancellation, proved from Pascal rather than from a
factorial quotient or an assumed inversion theorem. -/
theorem binomial_kernel_exact (n j : Nat) :
    BinomialKernel n j = if j = n then AlternatingSign n else 0 := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [BinomialKernel, IntPrefixSum, finListing, Binomial, AlternatingSign, List.finRange_succ]
    | succ j => simp [BinomialKernel, IntPrefixSum, finListing, Binomial, List.finRange_succ]
  | succ n ih =>
    cases j with
    | zero => rw [binomial_kernel_zero_column, if_neg (by omega)]
    | succ j =>
      rw [binomial_kernel_succ, ih]
      by_cases same : j = n
      · subst j
        simp [alternating_sign_succ]
      · rw [if_neg same, if_neg (by omega), Int.neg_zero]

theorem binomial_kernel_bounded (m n j : Nat) (bounded : n ≤ m) :
    IntPrefixSum (m + 1) (fun s => AlternatingSign s *
      (Binomial n s : Int) * (Binomial s j : Int)) = BinomialKernel n j := by
  apply int_prefix_sum_truncate _ (n + 1) (m + 1) (by omega)
  intro s lower _
  simp only [binomial_above n s (by omega), Int.natCast_zero, Int.mul_zero, Int.zero_mul]

theorem binomial_inverse_kernel (m n j : Nat) (bounded : n ≤ m) :
    IntPrefixSum (m + 1) (fun s => AlternatingSign (s + j) *
      (Binomial s j : Int) * (Binomial n s : Int)) = if n = j then 1 else 0 := by
  have rearrange : (fun s => AlternatingSign (s + j) * (Binomial s j : Int) * (Binomial n s : Int)) =
      (fun s => AlternatingSign j * (AlternatingSign s * (Binomial n s : Int) * (Binomial s j : Int))) := by
    funext s
    simp only [alternating_sign_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [rearrange, int_prefix_sum_mul_left, binomial_kernel_bounded m n j bounded, binomial_kernel_exact]
  by_cases same : n = j
  · subst n
    rw [if_pos rfl, if_pos rfl, alternating_sign_square]
  · rw [if_neg (Ne.symm same), if_neg same, Int.mul_zero]

end ReducibleFlow.Formal

