module
public import BlockTable

@[expose] public section

namespace ReducibleFlow.Formal

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

theorem nat_prefix_sum_zero (weight : Nat → Nat) : NatPrefixSum 0 weight = 0 := rfl

theorem nat_prefix_sum_succ (n : Nat) (weight : Nat → Nat) :
    NatPrefixSum (n + 1) weight = NatPrefixSum n weight + weight n := by
  unfold NatPrefixSum
  change ((List.finRange (n + 1)).map (fun i => weight i.val)).sum = _
  rw [List.finRange_succ_last]
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

theorem nat_prefix_sum_truncate (weight : Nat → Nat) (m n : Nat) (bounded : m ≤ n)
    (zeroTail : ∀ i, m ≤ i → i < n → weight i = 0) : NatPrefixSum n weight = NatPrefixSum m weight := by
  induction n generalizing m with
  | zero =>
    have same : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases same : m = n + 1
    · rw [same]
    · have before : m ≤ n := by omega
      rw [nat_prefix_sum_succ, zeroTail n before (by omega), Nat.add_zero]
      exact ih m before (fun i lower upper => zeroTail i lower (by omega))

/-- This is exactly the manuscript's m=1,...,v-k+1 summation,
with m=i+1, v=n+1 and its block count k+1. The omitted terms are
proved zero, rather than removed as a numerical optimization. -/
theorem cone_block_number_recurrence_truncated (n k : Nat) (bounded : k ≤ n) :
    ConeBlockNumber (n + 1) (k + 1) =
      ((finListing (n - k + 1)).elements.map (fun i =>
        Binomial n i.val * (i.val + 1) * ConeNumber (i.val + 1) * ConeBlockNumber (n - i.val) k)).sum := by
  rw [cone_block_number_recurrence]
  let weight : Nat → Nat := fun i =>
    Binomial n i * (i + 1) * ConeNumber (i + 1) * ConeBlockNumber (n - i) k
  change NatPrefixSum (n + 1) weight = NatPrefixSum (n - k + 1) weight
  apply nat_prefix_sum_truncate weight (n - k + 1) (n + 1)
  · omega
  · intro i lower upper
    have above : n - i < k := by omega
    unfold weight
    rw [cone_block_number_above_size (n - i) k above, Nat.mul_zero]

end ReducibleFlow.Formal

