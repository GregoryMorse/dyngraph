module
public import IntegerSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A : Type u}

open Classical

theorem int_prefix_sum_single_left (n a : Nat) (bounded : a < n) (value : Int) :
    IntPrefixSum n (fun i => if a = i then value else 0) = value := by
  have mask : (fun i => if a = i then value else 0) = (fun i => if i = a then value else 0) := by
    funext i
    by_cases same : i = a
    · rw [if_pos same, if_pos same.symm]
    · rw [if_neg same, if_neg (Ne.symm same)]
  rw [mask]
  exact int_prefix_sum_single n a bounded (fun _ => value)

theorem int_prefix_sum_pair_single (n m a b : Nat) (firstBound : a < n) (secondBound : b < m)
    (value : Int) :
    IntPrefixSum n (fun i => IntPrefixSum m (fun j => if a = i ∧ b = j then value else 0)) = value := by
  have row (i : Nat) : IntPrefixSum m (fun j => if a = i ∧ b = j then value else 0) =
      if a = i then value else 0 := by
    by_cases same : a = i
    · simp only [same, true_and, if_true]
      exact int_prefix_sum_single_left m b secondBound value
    · simp only [same, false_and, if_false]
      exact sum_map_zero_integer _
  have rows := int_prefix_sum_congr n _ _ (fun i _ => row i)
  exact rows.trans (int_prefix_sum_single_left n a firstBound value)

theorem int_prefix_sum_list_exchange (n : Nat) (labels : List A) (weight : A → Nat → Int) :
    (labels.map (fun a => IntPrefixSum n (weight a))).sum =
      IntPrefixSum n (fun i => (labels.map (fun a => weight a i)).sum) :=
  sum_map_exchange_integer labels (finListing n).elements (fun a i => weight a i.val)

theorem integer_pair_tag_prefix_grouping (labels : List A) (n m : Nat) (first second : A → Nat)
    (bounds : ∀ a, a ∈ labels → first a < n ∧ second a < m) (weight : A → Int) :
    (labels.map weight).sum =
      IntPrefixSum n (fun i => IntPrefixSum m (fun j =>
        (labels.map (fun a => if first a = i ∧ second a = j then weight a else 0)).sum)) := by
  have points := congrArg List.sum (List.map_congr_left (fun a member =>
    (int_prefix_sum_pair_single n m (first a) (second a) (bounds a member).1 (bounds a member).2
      (weight a)).symm))
  refine points.trans ?_
  rw [int_prefix_sum_list_exchange]
  exact int_prefix_sum_congr n _ _ (fun _ _ => int_prefix_sum_list_exchange m _ _)

end ReducibleFlow.Formal

