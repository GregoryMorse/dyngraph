module
public import IntegerPairWeightedTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A : Type u}

open Classical

theorem integer_four_weighted_tag_grouping (labels : List A) (n m p q : Nat)
    (first second third fourth : A → Nat)
    (bounds : ∀ a, a ∈ labels → first a < n ∧ second a < m ∧ third a < p ∧ fourth a < q)
    (weight : A → Int) (value : Nat → Nat → Nat → Nat → Int) :
    (labels.map (fun a => weight a * value (first a) (second a) (third a) (fourth a))).sum =
      IntPrefixSum n (fun i => IntPrefixSum m (fun j => IntPrefixSum p (fun k => IntPrefixSum q (fun l =>
        (labels.map (fun a => if first a = i ∧ second a = j ∧ third a = k ∧ fourth a = l
          then weight a else 0)).sum * value i j k l)))) := by
  have grouped := integer_pair_tag_prefix_grouping labels n m first second
    (fun a member => ⟨(bounds a member).1, (bounds a member).2.1⟩)
    (fun a => weight a * value (first a) (second a) (third a) (fourth a))
  refine grouped.trans ?_
  apply int_prefix_sum_congr
  intro i _
  apply int_prefix_sum_congr
  intro j _
  have factors : (fun a => if first a = i ∧ second a = j then
        weight a * value (first a) (second a) (third a) (fourth a) else (0 : Int)) =
      (fun a => (if first a = i ∧ second a = j then weight a else 0) * value i j (third a) (fourth a)) := by
    funext a
    by_cases hit : first a = i ∧ second a = j
    · rw [if_pos hit, if_pos hit, hit.1, hit.2]
    · rw [if_neg hit, if_neg hit, Int.zero_mul]
  rw [factors]
  refine (integer_pair_weighted_tag_grouping labels p q third fourth
    (fun a member => ⟨(bounds a member).2.2.1, (bounds a member).2.2.2⟩)
    (fun a => if first a = i ∧ second a = j then weight a else 0) (value i j)).trans ?_
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  apply congrArg (fun coefficient => coefficient * value i j k l)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases h1 : first a = i <;> by_cases h2 : second a = j <;>
    by_cases h3 : third a = k <;> by_cases h4 : fourth a = l <;> simp [h1, h2, h3, h4]

end ReducibleFlow.Formal

