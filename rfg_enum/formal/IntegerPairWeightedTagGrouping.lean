module
public import IntegerPairTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A : Type u}

open Classical

theorem integer_pair_weighted_tag_grouping (labels : List A) (n m : Nat) (first second : A → Nat)
    (bounds : ∀ a, a ∈ labels → first a < n ∧ second a < m) (weight : A → Int) (value : Nat → Nat → Int) :
    (labels.map (fun a => weight a * value (first a) (second a))).sum =
      IntPrefixSum n (fun i => IntPrefixSum m (fun j =>
        (labels.map (fun a => if first a = i ∧ second a = j then weight a else 0)).sum * value i j)) := by
  refine (integer_pair_tag_prefix_grouping labels n m first second bounds
    (fun a => weight a * value (first a) (second a))).trans ?_
  apply int_prefix_sum_congr
  intro i _
  apply int_prefix_sum_congr
  intro j _
  rw [← sum_map_mul_right_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases hit : first a = i ∧ second a = j
  · rw [if_pos hit, if_pos hit, hit.1, hit.2]
  · rw [if_neg hit, if_neg hit, Int.zero_mul]

end ReducibleFlow.Formal

