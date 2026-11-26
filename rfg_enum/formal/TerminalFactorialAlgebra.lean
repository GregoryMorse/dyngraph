module
public import TerminalBlockEvaluation
public import ExponentialFactorials
public import FinitePrefixSum
public import WeightedRowCapacities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem terminal_block_binomial_factor (r k : Nat) (bounded : k ≤ r) :
    Binomial r k * TerminalBlockContribution r k =
      Factorial r * (if k = 0 then 0 else 2 * 3 ^ (k - 1)) := by
  by_cases zero : k = 0
  · simp [TerminalBlockContribution, zero]
  · unfold TerminalBlockContribution
    rw [if_neg zero, if_neg zero]
    calc
      Binomial r k * (2 * Factorial k * 3 ^ (k - 1) * Factorial (r - k)) =
          (Binomial r k * Factorial k * Factorial (r - k)) * (2 * 3 ^ (k - 1)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = _ := by rw [binomial_factorial_identity r k bounded]

theorem terminal_geometric_sum (r : Nat) :
    NatPrefixSum (r + 1) (fun k => if k = 0 then 0 else 2 * 3 ^ (k - 1)) = 3 ^ r - 1 := by
  induction r with
  | zero => simp [nat_prefix_sum_succ, nat_prefix_sum_zero]
  | succ r ih =>
    rw [nat_prefix_sum_succ (r + 1), ih]
    have positive : 0 < 3 ^ r := Nat.pow_pos (by decide)
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.pow_succ]
    omega

theorem terminal_block_sum_factorial (r : Nat) :
    ((finListing (r + 1)).elements.map (fun k =>
      Binomial r k.val * TerminalBlockContribution r k.val)).sum =
      Factorial r * (3 ^ r - 1) := by
  have rows : ∀ k : Fin (r + 1),
      Binomial r k.val * TerminalBlockContribution r k.val =
        Factorial r * (if k.val = 0 then 0 else 2 * 3 ^ (k.val - 1)) :=
    fun k => terminal_block_binomial_factor r k.val (by omega)
  rw [congrArg List.sum (List.map_congr_left (fun k _ => rows k)), sum_map_mul_left_nat]
  exact congrArg (Factorial r * ·) (terminal_geometric_sum r)

theorem terminal_flat_plus_nested_factorial (r : Nat) :
    Factorial r + ((finListing (r + 1)).elements.map (fun k =>
      Binomial r k.val * TerminalBlockContribution r k.val)).sum = Factorial r * 3 ^ r := by
  rw [terminal_block_sum_factorial]
  have positive : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have split : 3 ^ r = 1 + (3 ^ r - 1) := by omega
  calc
    Factorial r + Factorial r * (3 ^ r - 1) = Factorial r * (1 + (3 ^ r - 1)) := by
      rw [Nat.mul_add, Nat.mul_one]
    _ = Factorial r * 3 ^ r := congrArg (Factorial r * ·) split.symm

end ReducibleFlow.Formal

