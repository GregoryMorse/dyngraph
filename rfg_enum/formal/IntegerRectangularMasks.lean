module
public import IntegerAddedPairMasks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem int_prefix_rectangular_mask (cap ku km : Nat) (firstBound : ku < cap) (secondBound : km < cap)
    (value : Nat → Nat → Int) :
    IntPrefixSum cap (fun a => IntPrefixSum cap (fun b =>
      if a ≤ ku ∧ b ≤ km then value a b else 0)) =
      IntPrefixSum (ku + 1) (fun a => IntPrefixSum (km + 1) (value a)) := by
  have trim := int_prefix_sum_truncate
    (fun a => IntPrefixSum cap (fun b => if a ≤ ku ∧ b ≤ km then value a b else 0))
    (ku + 1) cap (by omega) (by
      intro a lower _
      have impossible : ¬ a ≤ ku := by omega
      simp only [impossible, false_and, if_false]
      exact sum_map_zero_integer _)
  refine trim.trans ?_
  apply int_prefix_sum_congr
  intro a bound
  have allowed : a ≤ ku := by omega
  have trimRow := int_prefix_sum_truncate
    (fun b => if a ≤ ku ∧ b ≤ km then value a b else 0)
    (km + 1) cap (by omega) (by
      intro b lower _
      exact if_neg (fun hit => by omega))
  refine trimRow.trans ?_
  apply int_prefix_sum_congr
  intro b bound
  exact if_pos ⟨allowed, by omega⟩

end ReducibleFlow.Formal

