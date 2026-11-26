module
public import LabeledTableCachedEvaluation
public import IntegerMagnitudeBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem region_envelope_exponent_bound (width vertices pools : Nat)
    (vertexBound : vertices ≤ width) (poolBound : pools ≤ width) :
    3 * (vertices * vertices) + pools * vertices ≤ 4 * (width * width) := by
  have internal := Nat.mul_le_mul vertexBound vertexBound
  have feeder := Nat.mul_le_mul poolBound vertexBound
  omega

theorem region_block_number_magnitude_bound (bound n k : Nat) (nBound : n ≤ bound) :
    RegionBlockNumber n k ≤ 2 ^ (4 * ((bound + 1) * (bound + 1))) := by
  have population := region_block_layer_population_bound (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k
  rw [fin_listing_length] at population
  exact Nat.le_trans population (Nat.pow_le_pow_of_le (by omega)
    (by simpa only [Nat.one_mul] using
      region_envelope_exponent_bound (bound + 1) (n + 1) 1 (by omega) (by omega)))

theorem region_acyclic_number_magnitude_bound (bound n k : Nat) (nBound : n ≤ bound) :
    RegionAcyclicAssemblyNumber n k ≤ 2 ^ (4 * ((bound + 1) * (bound + 1))) := by
  have population := region_acyclic_assembly_population_bound (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k
  rw [fin_listing_length] at population
  exact Nat.le_trans population (Nat.pow_le_pow_of_le (by omega)
    (by simpa only [Nat.one_mul] using
      region_envelope_exponent_bound (bound + 1) (n + 1) 1 (by omega) (by omega)))

theorem region_reachable_number_magnitude_bound (bound a n k : Nat) (aBound : a ≤ bound) (nBound : n ≤ bound) :
    RegionReachablePoolAssemblyNumber a n k ≤ 2 ^ (4 * ((bound + 1) * (bound + 1))) := by
  have population := region_reachable_pool_assembly_population_bound (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k
  rw [fin_listing_length, fin_listing_length] at population
  exact Nat.le_trans population (Nat.pow_le_pow_of_le (by omega)
    (region_envelope_exponent_bound (bound + 1) (n + 1) a (by omega) (by omega)))

theorem marked_reachable_number_magnitude_bound (bound a unmarked marked k : Nat)
    (aBound : a ≤ bound) (massBound : unmarked + marked ≤ bound) :
    (MarkedReachableAssemblyNumber a unmarked marked k).natAbs ≤ 2 ^ (4 * ((bound + 1) * (bound + 1))) := by
  have population := fixed_reachable_marked_assembly_signed_bound (finListing a)
    (sumListing (finListing marked) (finListing (unmarked + 1)))
    (.inr ⟨0, Nat.zero_lt_succ unmarked⟩) canonicalSinkColor k
  simp only [sumListing, List.length_append, List.length_map, fin_listing_length] at population
  exact Nat.le_trans population (Nat.pow_le_pow_of_le (by omega)
    (region_envelope_exponent_bound (bound + 1) (marked + (unmarked + 1)) a (by omega) (by omega)))

theorem marked_sink_table_magnitude_bound (bound unmarked marked k : Nat)
    (massBound : unmarked + marked ≤ bound) (kBound : k ≤ bound) :
    (markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k).natAbs ≤
      2 ^ (10 * ((bound + 1) * (bound + 1))) := by
  let width := bound + 1
  let square := width * width
  have term : ∀ m, m < k + 1 →
      (AlternatingSign m * (RegionAcyclicAssemblyNumber unmarked (k - m) : Int) *
        (RegionBlockNumber marked m : Int) * (2 ^ (unmarked * m) : Nat)).natAbs ≤ 2 ^ (9 * square) := by
    intro m mBound
    have first := region_acyclic_number_magnitude_bound bound unmarked (k - m) (by omega)
    have second := region_block_number_magnitude_bound bound marked m (by omega)
    have dyadic : (2 ^ (unmarked * m) : Nat) ≤ 2 ^ square :=
      Nat.pow_le_pow_of_le (by omega) (Nat.mul_le_mul (by dsimp [width]; omega) (by dsimp [width]; omega))
    have pair := integer_product_power_magnitude_bound
      (RegionAcyclicAssemblyNumber unmarked (k - m) : Int) (RegionBlockNumber marked m : Int)
      (4 * square) (4 * square) first second
    have triple := integer_product_power_magnitude_bound _ (2 ^ (unmarked * m) : Nat)
      (4 * square + 4 * square) square pair dyadic
    rw [show 4 * square + 4 * square + square = 9 * square by omega] at triple
    simpa only [Int.natAbs_mul, alternating_sign_nat_abs, Nat.one_mul, Int.natAbs_natCast] using triple
  have sum := integer_prefix_sum_magnitude_bound (k + 1) _ (2 ^ (9 * square)) term
  have size : k + 1 ≤ 2 ^ square := Nat.le_trans (show k + 1 ≤ width by dsimp [width]; omega)
    (width_le_square_power_two width (by dsimp [width]; omega))
  have expanded : (2 ^ square) * (2 ^ (9 * square)) = 2 ^ (10 * square) := by
    rw [← Nat.pow_add]
    exact congrArg (fun exponent => 2 ^ exponent) (by omega)
  have scaled := Nat.mul_le_mul_right (2 ^ (9 * square)) size
  rw [expanded] at scaled
  exact Nat.le_trans sum scaled

theorem labeled_table_stored_magnitude_bound (bound : Nat) (address : LabeledTableAddress)
    (bounded : LabeledTableWithin bound address) :
    (labeledTableValue address).natAbs ≤ 2 ^ (10 * ((bound + 1) * (bound + 1))) := by
  let width := bound + 1
  change (labeledTableValue address).natAbs ≤ 2 ^ (10 * (width * width))
  have square : bound ≤ width * width := by
    have step : width ≤ width * width := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left width (show 1 ≤ width by dsimp [width]; omega)
    dsimp [width] at *
    omega
  have loosen : 2 ^ (4 * (width * width)) ≤ 2 ^ (10 * (width * width)) := Nat.pow_le_pow_of_le (by omega) (by omega)
  cases address with
  | binomial n k =>
    simp only [labeledTableValue, Int.natAbs_natCast]
    exact Nat.le_trans (binomial_power_two_bound n k) (Nat.pow_le_pow_of_le (by omega) (by have small := bounded.1; omega))
  | dyadic exponent =>
    simp only [labeledTableValue, Int.natAbs_natCast]
    apply Nat.pow_le_pow_of_le (by omega)
    have larger := Nat.mul_le_mul (show bound ≤ width by dsimp [width]; omega) (show bound ≤ width by dsimp [width]; omega)
    change exponent ≤ bound * bound at bounded
    omega
  | strong n =>
    simp only [labeledTableValue, Int.natAbs_natCast]
    have count := strong_root_number_population_bound n
    have larger := Nat.mul_le_mul (show n ≤ width by exact Nat.le_trans bounded (by dsimp [width]; omega))
      (show n ≤ width by exact Nat.le_trans bounded (by dsimp [width]; omega))
    exact Nat.le_trans count (Nat.pow_le_pow_of_le (by omega) (by omega))
  | blocks n k => exact Nat.le_trans (region_block_number_magnitude_bound bound n k bounded.1) loosen
  | acyclic n k => exact Nat.le_trans (region_acyclic_number_magnitude_bound bound n k bounded.1) loosen
  | reachable a n k => exact Nat.le_trans (region_reachable_number_magnitude_bound bound a n k bounded.1 bounded.2.1) loosen
  | marked unmarked marked k => exact marked_sink_table_magnitude_bound bound unmarked marked k bounded.1 bounded.2
  | markedReachable a unmarked marked k =>
    exact Nat.le_trans (marked_reachable_number_magnitude_bound bound a unmarked marked k bounded.1 bounded.2.1) loosen
  | source n =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have count := simple_labeled_population_bound (finListing (n + 1)) (RootedSource ⟨0, Nat.zero_lt_succ n⟩)
      rw [fin_listing_length] at count
      have larger := Nat.mul_le_mul (show n + 1 ≤ width by exact Nat.le_trans bounded (by dsimp [width]; omega))
        (show n + 1 ≤ width by exact Nat.le_trans bounded (by dsimp [width]; omega))
      exact Nat.le_trans count (Nat.pow_le_pow_of_le (by omega) (by omega))
  | rooted n =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have count := simple_labeled_population_bound (finListing (n + 1)) (RootedReducible ⟨0, Nat.zero_lt_succ n⟩)
      rw [fin_listing_length] at count
      have larger := Nat.mul_le_mul (show n + 1 ≤ width by exact Nat.le_trans bounded (by dsimp [width]; omega))
        (show n + 1 ≤ width by exact Nat.le_trans bounded (by dsimp [width]; omega))
      exact Nat.le_trans count (Nat.pow_le_pow_of_le (by omega) (by omega))

end ReducibleFlow.Formal

