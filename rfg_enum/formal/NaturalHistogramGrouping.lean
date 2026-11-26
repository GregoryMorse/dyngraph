module
public import AnchoredCycleMultiplicityGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {B : Type w} {I : Type u} {C : Type z}

open Classical

noncomputable def fiberConstantNatValue (tag : A → B) (weight : A → Nat) (b : B) : Nat :=
  if represented : ∃ a, tag a = b then weight (Classical.choose represented) else 0

theorem fiber_constant_nat_value_at (tag : A → B) (weight : A → Nat)
    (constant : ∀ a b, tag a = tag b → weight a = weight b) (a : A) :
    fiberConstantNatValue tag weight (tag a) = weight a := by
  have represented : ∃ b, tag b = tag a := ⟨a, rfl⟩
  unfold fiberConstantNatValue
  rw [dif_pos represented]
  exact constant (Classical.choose represented) a (Classical.choose_spec represented)

theorem fiber_constant_nat_value_unrepresented (tag : A → B) (weight : A → Nat) (b : B)
    (missing : ¬ ∃ a, tag a = b) : fiberConstantNatValue tag weight b = 0 := by
  unfold fiberConstantNatValue
  rw [dif_neg missing]

theorem anchored_cycle_histogram_nat_sum (cycles : FiniteListing I) (classes : FiniteListing C)
    (anchor : I) (tag : I → C)
    (value : FiberSelectionVector (remainingCycleListing cycles anchor) (fun i => tag i.val) → Nat) :
    ((anchoredCycleSelectionListing cycles anchor).elements.map (fun selected =>
      value (AnchoredCycleHistogram cycles anchor tag selected))).sum =
      ((fiberSelectionVectorListing (remainingCycleListing cycles anchor) classes (fun i => tag i.val)).elements.map
        (fun counts => (classes.elements.map (fun c =>
          Binomial (tagFiberListing (remainingCycleListing cycles anchor) (fun i => tag i.val) c).elements.length
            (counts c).val)).prod * value counts)).sum := by
  apply Int.ofNat.inj
  have grouped := anchored_cycle_histogram_integer_sum cycles classes anchor tag (fun counts => (value counts : Int))
  rw [sum_map_nat_cast] at grouped
  refine grouped.trans ?_
  refine (congrArg List.sum (List.map_congr_left (fun counts _ => ?_))).trans (sum_map_nat_cast _ _)
  rw [product_map_nat_cast, ← Int.natCast_mul]

end ReducibleFlow.Formal

