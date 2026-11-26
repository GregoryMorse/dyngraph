module
public import IntegerPairWeightedTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

theorem int_prefix_added_pair_mask (cap ku km a b : Nat) (firstBound : ku < cap) (secondBound : km < cap)
    (value : Nat → Nat → Int) :
    IntPrefixSum cap (fun c => IntPrefixSum cap (fun d =>
      if a + c = ku ∧ b + d = km then value c d else 0)) =
        if a ≤ ku ∧ b ≤ km then value (ku - a) (km - b) else 0 := by
  by_cases possible : a ≤ ku ∧ b ≤ km
  · rw [if_pos possible]
    have masks (c d : Nat) : (if a + c = ku ∧ b + d = km then value c d else 0) =
        if ku - a = c ∧ km - b = d then value (ku - a) (km - b) else 0 := by
      by_cases hit : a + c = ku ∧ b + d = km
      · have equal : ku - a = c ∧ km - b = d := by omega
        rw [if_pos hit, if_pos equal, equal.1, equal.2]
      · have absent : ¬ (ku - a = c ∧ km - b = d) := by omega
        rw [if_neg hit, if_neg absent]
    have rows := int_prefix_sum_congr cap _ _ (fun c _ => int_prefix_sum_congr cap _ _ (fun d _ => masks c d))
    exact rows.trans (int_prefix_sum_pair_single cap cap (ku - a) (km - b) (by omega) (by omega) _)
  · rw [if_neg possible]
    have rows (c : Nat) : IntPrefixSum cap (fun d => if a + c = ku ∧ b + d = km then value c d else 0) = 0 := by
      have points := int_prefix_sum_congr cap
        (fun d => if a + c = ku ∧ b + d = km then value c d else 0) (fun _ => 0)
        (fun d _ => if_neg (show ¬ (a + c = ku ∧ b + d = km) from by omega))
      exact points.trans (sum_map_zero_integer _)
    exact (int_prefix_sum_congr cap _ _ (fun c _ => rows c)).trans (sum_map_zero_integer _)

end ReducibleFlow.Formal

