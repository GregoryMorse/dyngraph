module
public import ExistentialHeaders

@[expose] public section

namespace ReducibleFlow.Formal

theorem binomial_one_column (n : Nat) : Binomial n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Binomial n 0 + Binomial n 1 = n + 1
    rw [binomial_zero_column, ih, Nat.add_comm]

/-- The moment identity in the paper's canonical R_s notation. -/
theorem root_moment_binomial_identity (m s : Nat) (bounded : s ≤ m) :
    Binomial m s * RootMomentNumber m s =
      NatPrefixSum (m + 1) (fun j => Binomial j s * HeaderDistribution m j) :=
  (root_moment_mass m s bounded).symm.trans (binomial_moment_mass_distribution m s)

/-- The additional signed moment identity implied by N_1(m)=0.
Here s=t+1, so AlternatingSign t is exactly (-1)^(s-1). -/
theorem one_header_moment_identity (m : Nat) (nontrivial : 2 ≤ m) :
    IntPrefixSum m (fun t => AlternatingSign t * ((t + 1 : Nat) : Int) *
      (Binomial m (t + 1) : Int) * (RootMomentNumber m (t + 1) : Int)) = 0 := by
  have inverse := header_distribution_binomial_inversion m 1 (by omega)
  have length : m - 1 + 1 = m := by omega
  rw [header_distribution_one_zero m nontrivial, Int.natCast_zero, length] at inverse
  have normalize : IntPrefixSum m (fun t => AlternatingSign t * (Binomial (1 + t) 1 : Int) *
      (Binomial m (1 + t) : Int) * (RootMomentNumber m (1 + t) : Int)) =
      IntPrefixSum m (fun t => AlternatingSign t * ((t + 1 : Nat) : Int) *
        (Binomial m (t + 1) : Int) * (RootMomentNumber m (t + 1) : Int)) := by
    apply int_prefix_sum_congr
    intro t _
    rw [binomial_one_column, Nat.add_comm 1 t]
  exact normalize.symm.trans inverse.symm

end ReducibleFlow.Formal

