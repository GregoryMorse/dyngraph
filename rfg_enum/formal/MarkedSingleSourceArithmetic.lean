module
public import MarkedSingleSourceFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def markedSingleSourceTable : Nat → Nat → Nat → Nat → Bool → Nat → Bool → Int
  | 0, _, _, _, _, _, _ => 0
  | 1, _, _, _, _, _, _ => 0
  | n + 2, d, l, e, s, o, q => IntPrefixSum (n + 2) (fun m =>
      markedDAGSourceSinkTable (n + 1) m l e o * (markedSourceCoverKernel (n + 1) m e d s q : Int))

theorem marked_single_source_table_exact (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    markedSingleSourceTable n d l e s o q = (MarkedSingleSourceNumber n d l e s o q : Int) := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      rw [markedSingleSourceTable, marked_single_source_number_formula n d l e s o q]
      apply int_prefix_sum_congr
      intro m _
      rw [marked_dag_source_sink_table_exact]

theorem marked_single_source_table_nonnegative (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    0 ≤ markedSingleSourceTable n d l e s o q := by
  rw [marked_single_source_table_exact]
  omega

theorem marked_single_source_number_zero (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber 0 d l e s o q = 0 := rfl

theorem marked_single_source_number_one (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber 1 d l e s o q = 0 := rfl

theorem marked_source_cover_kernel_unit (d : Nat) (s q : Bool) :
    markedSourceCoverKernel 1 1 0 d s q = if d = 1 ∧ s = true ∧ q = true then 1 else 0 := by
  cases d with
  | zero => cases s <;> cases q <;> simp [markedSourceCoverKernel, bitValue]
  | succ d => cases d with
    | zero => cases s <;> cases q <;> simp [markedSourceCoverKernel, bitValue, Binomial]
    | succ d => cases s <;> cases q <;> simp [markedSourceCoverKernel, bitValue, Binomial]

theorem marked_single_source_number_two (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber 2 d l e s o q =
      if d = 1 ∧ l = 1 ∧ e = 0 ∧ s = true ∧ o = 0 ∧ q = true then 1 else 0 := by
  have count := marked_single_source_number_formula 0 d l e s o q
  simp only [Nat.zero_add, int_prefix_sum_succ, int_prefix_sum_zero] at count
  rw [marked_dag_source_sink_number_one 0 l e o, marked_dag_source_sink_number_one 1 l e o] at count
  by_cases core : l = 1 ∧ e = 0 ∧ o = 0
  · obtain ⟨hl, he, ho⟩ := core
    subst l
    subst e
    subst o
    simp only [Nat.zero_ne_one, false_and, if_false, Int.natCast_zero, Int.zero_mul,
      Int.zero_add, and_self, if_true, Int.natCast_one, Int.one_mul,
      marked_source_cover_kernel_unit] at count
    by_cases accepted : d = 1 ∧ s = true ∧ q = true
    · rw [if_pos accepted] at count
      simpa [accepted.1, accepted.2.1, accepted.2.2] using (Int.ofNat_inj.mp count)
    · rw [if_neg accepted] at count
      have rejected : ¬ (d = 1 ∧ 1 = 1 ∧ 0 = 0 ∧ s = true ∧ 0 = 0 ∧ q = true) :=
        fun all => accepted ⟨all.1, all.2.2.2.1, all.2.2.2.2.2⟩
      rw [if_neg rejected]
      omega
  · have rejected : ¬ (d = 1 ∧ l = 1 ∧ e = 0 ∧ s = true ∧ o = 0 ∧ q = true) :=
      fun all => core ⟨all.2.1, all.2.2.1, all.2.2.2.2.1⟩
    simp [core] at count
    rw [if_neg rejected]
    omega

theorem marked_single_source_table_two (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    markedSingleSourceTable 2 d l e s o q =
      if d = 1 ∧ l = 1 ∧ e = 0 ∧ s = true ∧ o = 0 ∧ q = true then 1 else 0 := by
  rw [marked_single_source_table_exact, marked_single_source_number_two]
  by_cases accepted : d = 1 ∧ l = 1 ∧ e = 0 ∧ s = true ∧ o = 0 ∧ q = true <;> simp [accepted]

end ReducibleFlow.Formal

