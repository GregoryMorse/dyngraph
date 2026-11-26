module
public import MarkedDAGArithmetic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem int_prefix_selected_total (n j : Nat) (value : Nat → Int)
    (outside : n ≤ j → value j = 0) :
    IntPrefixSum n (fun i => if i = j then value i else 0) = value j := by
  by_cases bounded : j < n
  · exact int_prefix_sum_single n j bounded value
  · have zero := outside (by omega)
    rw [zero]
    apply (int_prefix_sum_congr n _ (fun _ => (0 : Int)) (fun i small => by
      have different : i ≠ j := by omega
      rw [if_neg different])).trans
    exact int_prefix_sum_constant_zero n

theorem int_prefix_guarded_selected_total (n j : Nat) (value : Nat → Int)
    (outside : n ≤ j → value j = 0) (active : Prop) [Decidable active] :
    IntPrefixSum n (fun i => if active ∧ i = j then value i else 0) =
      if active then value j else 0 := by
  by_cases enabled : active
  · simp only [enabled, true_and, if_true]
    exact int_prefix_selected_total n j value outside
  · simp only [enabled, false_and, if_false]
    exact int_prefix_sum_constant_zero n

theorem int_prefix_three_tag_total (n i j k : Nat) (value : Nat → Nat → Nat → Int)
    (outside : ∀ a b c, n ≤ a ∨ n ≤ b ∨ n ≤ c → value a b c = 0) :
    IntPrefixSum n (fun a => IntPrefixSum n (fun b => IntPrefixSum n (fun c =>
      if a = i ∧ b = j ∧ c = k then value a b c else 0))) = value i j k := by
  have last (a b : Nat) : IntPrefixSum n (fun c =>
      if a = i ∧ b = j ∧ c = k then value a b c else 0) =
        if a = i ∧ b = j then value a b k else 0 := by
    simpa only [and_assoc] using int_prefix_guarded_selected_total n k (value a b)
      (fun large => outside a b k (Or.inr (Or.inr large))) (a = i ∧ b = j)
  have middle (a : Nat) : IntPrefixSum n (fun b => IntPrefixSum n (fun c =>
      if a = i ∧ b = j ∧ c = k then value a b c else 0)) =
        if a = i then value a j k else 0 := by
    have reduced := int_prefix_sum_congr n _ _ (fun b _ => last a b)
    exact reduced.trans (int_prefix_guarded_selected_total n j (fun b => value a b k)
      (fun large => outside a j k (Or.inr (Or.inl large))) (a = i))
  have reduced := int_prefix_sum_congr n _ _ (fun a _ => middle a)
  exact reduced.trans (int_prefix_selected_total n i (fun a => value a j k)
    (fun large => outside i j k (Or.inl large)))

end ReducibleFlow.Formal

