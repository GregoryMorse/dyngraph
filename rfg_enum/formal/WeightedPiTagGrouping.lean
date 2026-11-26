module
public import WeightedIntegerPiSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {B : A → Type w} {C : A → Type z}

open Classical

theorem weighted_tag_grouping_integer {X : Type u} {Y : Type w}
    (population : List X) (tags : FiniteListing Y) (tag : X → Y)
    (weight : X → Int) (value : Y → Int) :
    (population.map (fun x => weight x * value (tag x))).sum =
      (tags.elements.map (fun y =>
        (population.map (fun x => if tag x = y then weight x else 0)).sum * value y)).sum := by
  have pointwise : ∀ x,
      weight x * value (tag x) =
        (tags.elements.map (fun y => if tag x = y then weight x * value y else 0)).sum := by
    intro x
    have masks : (fun y => if tag x = y then weight x * value y else 0) =
        (fun y => if y = tag x then weight x * value (tag x) else 0) := by
      funext y
      by_cases same : tag x = y
      · subst y; rfl
      · rw [if_neg same, if_neg (Ne.symm same)]
    rw [masks]
    exact (sum_map_single_integer tags.nodup (tag x) (tags.complete _) _).symm
  have expanded := congrArg List.sum (List.map_congr_left (l := population)
    (fun x _ => pointwise x))
  refine expanded.trans ((sum_map_exchange_integer population tags.elements _).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  have factors : (fun x => if tag x = y then weight x * value y else 0) =
      (fun x => (if tag x = y then weight x else 0) * value y) := by
    funext x
    by_cases same : tag x = y <;> simp only [same, if_true, if_false, Int.zero_mul]
  rw [factors, sum_map_mul_right_integer]

theorem product_function_indicator (domain : FiniteListing A) (first second : ∀ a, C a)
    (weight : A → Int) :
    (domain.elements.map (fun a => if first a = second a then weight a else 0)).prod =
      if first = second then (domain.elements.map weight).prod else 0 := by
  by_cases same : first = second
  · rw [if_pos same]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    rw [if_pos (congrFun same a)]
  · rw [if_neg same]
    have missing : ∃ a, first a ≠ second a := Classical.byContradiction (fun absent =>
      same (funext (fun a => Classical.byContradiction (fun different => absent ⟨a, different⟩))))
    obtain ⟨a, different⟩ := missing
    exact list_product_zero_member_integer (List.mem_map.mpr ⟨a, domain.complete a, if_neg different⟩)

/-- Group a weighted product family simultaneously by one tag per
coordinate. The coefficient of each tag vector factors into the
independent fiber sums, including signed and empty-fiber cases. -/
theorem weighted_pi_tag_grouping_integer (domain : FiniteListing A)
    (source : ∀ a, FiniteListing (B a)) (target : ∀ a, FiniteListing (C a))
    (tag : ∀ a, B a → C a) (weight : ∀ a, B a → Int) (value : (∀ a, C a) → Int) :
    ((generalPiListing domain source).elements.map (fun f =>
      (domain.elements.map (fun a => weight a (f a))).prod * value (fun a => tag a (f a)))).sum =
      ((generalPiListing domain target).elements.map (fun g =>
        (domain.elements.map (fun a =>
          ((source a).elements.map (fun b => if tag a b = g a then weight a b else 0)).sum)).prod *
            value g)).sum := by
  have grouped := weighted_tag_grouping_integer (generalPiListing domain source).elements
    (generalPiListing domain target) (fun f a => tag a (f a))
    (fun f => (domain.elements.map (fun a => weight a (f a))).prod) value
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  apply congrArg (fun n => n * value g)
  have masks := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing domain source).elements) (fun f _ =>
      (product_function_indicator domain (fun a => tag a (f a)) g (fun a => weight a (f a))).symm))
  exact masks.trans (weighted_pi_sum_general_integer domain source
    (fun a b => if tag a b = g a then weight a b else 0))

end ReducibleFlow.Formal

