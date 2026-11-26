module
public import MarkedSingleSourceArithmetic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

theorem marked_source_cover_kernel_zero_degree (n m e : Nat) (positive : 0 < m) (s q : Bool) :
    markedSourceCoverKernel n m e 0 s q = 0 := by
  have noMandatory : ¬ m ≤ 0 := by omega
  have noMarkedMandatory : ¬ 1 + (m - 1) ≤ 0 := by omega
  have noOptionalMarked : ¬ 1 + m ≤ 0 := by omega
  by_cases zero : e = 0 <;> cases s <;>
    simp [markedSourceCoverKernel, bitValue, zero, noMandatory, noMarkedMandatory, noOptionalMarked]

theorem marked_single_source_slice_vanishes (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool)
    (empty : ∀ m, MarkedDAGSourceSinkNumber (n + 1) m l e o = 0) :
    MarkedSingleSourceNumber (n + 2) d l e s o q = 0 := by
  have count := marked_single_source_number_formula n d l e s o q
  simp only [empty, Int.natCast_zero, Int.zero_mul, int_prefix_sum_constant_zero] at count
  exact Int.ofNat_inj.mp count

theorem marked_single_source_zero_degree (n l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber n 0 l e s o q = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      have count := marked_single_source_number_formula n 0 l e s o q
      have terms (m : Nat) : (MarkedDAGSourceSinkNumber (n + 1) m l e o : Int) *
          (markedSourceCoverKernel (n + 1) m e 0 s q : Int) = 0 := by
        by_cases zero : m = 0
        · subst m
          have none : MarkedDAGSourceSinkNumber (n + 1) 0 l e o = 0 :=
            marked_dag_no_sources (optionListing (finListing n)) none l e o
          rw [none]
          simp only [Int.natCast_zero, Int.zero_mul]
        · rw [marked_source_cover_kernel_zero_degree _ m e (by omega) s q]
          simp only [Int.natCast_zero, Int.mul_zero]
      simp only [terms, int_prefix_sum_constant_zero] at count
      exact Int.ofNat_inj.mp count

theorem marked_single_source_zero_sinks (n d e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    MarkedSingleSourceNumber n d 0 e s o q = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      exact marked_single_source_slice_vanishes n d 0 e s o q (fun m =>
        marked_dag_no_sinks (optionListing (finListing n)) none m e o)

theorem marked_single_source_excess_monopoly (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool)
    (large : e < o) : MarkedSingleSourceNumber n d l e s o q = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      exact marked_single_source_slice_vanishes n d l e s o q (fun m =>
        marked_dag_excess_monopoly (optionListing (finListing n)) none m l e o large)

theorem marked_single_source_large_remainder_keys (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool)
    (large : n + 1 < l ∨ n + 1 < e ∨ n + 1 < o) :
    MarkedSingleSourceNumber (n + 2) d l e s o q = 0 := by
  apply marked_single_source_slice_vanishes
  intro m
  apply marked_dag_source_sink_count_above_bound
  rw [option_listing_size, fin_listing_length]
  exact Or.inr large

theorem marked_source_cover_kernel_non_source_no_monopoly (n m e d : Nat)
    (sources : 0 < m) (non_source : 0 < e) (s : Bool) :
    markedSourceCoverKernel n m e d s true = 0 := by
  have nonzero : e ≠ 0 := by omega
  have tooMany : ¬ 1 + m ≤ 1 := by omega
  cases s with
  | false => simp [markedSourceCoverKernel, nonzero]
  | true =>
    by_cases one : d = 1
    · simp [markedSourceCoverKernel, bitValue, nonzero, one, tooMany]
    · simp [markedSourceCoverKernel, nonzero, one]

theorem marked_single_source_non_source_no_monopoly (n d l e o : Nat) (s : Bool)
    (non_source : 0 < e) : MarkedSingleSourceNumber n d l e s o true = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      have count := marked_single_source_number_formula n d l e s o true
      have terms (m : Nat) : (MarkedDAGSourceSinkNumber (n + 1) m l e o : Int) *
          (markedSourceCoverKernel (n + 1) m e d s true : Int) = 0 := by
        by_cases zero : m = 0
        · subst m
          have none : MarkedDAGSourceSinkNumber (n + 1) 0 l e o = 0 :=
            marked_dag_no_sources (optionListing (finListing n)) none l e o
          rw [none]
          simp only [Int.natCast_zero, Int.zero_mul]
        · rw [marked_source_cover_kernel_non_source_no_monopoly _ m e d (by omega) non_source s]
          simp only [Int.natCast_zero, Int.mul_zero]
      simp only [terms, int_prefix_sum_constant_zero] at count
      exact Int.ofNat_inj.mp count

end ReducibleFlow.Formal

