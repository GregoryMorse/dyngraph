module
public import SubsetFiberMultiplicities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {A : Type u} {B : Type w} {V : Type z} {I : Type u} {C : Type w}

open Classical

noncomputable def fiberConstantIntegerValue (tag : A → B) (weight : A → Int) (b : B) : Int :=
  if represented : ∃ a, tag a = b then weight (Classical.choose represented) else 0

theorem fiber_constant_integer_value_at (tag : A → B) (weight : A → Int)
    (constant : ∀ a b, tag a = tag b → weight a = weight b) (a : A) :
    fiberConstantIntegerValue tag weight (tag a) = weight a := by
  have represented : ∃ b, tag b = tag a := ⟨a, rfl⟩
  unfold fiberConstantIntegerValue
  rw [dif_pos represented]
  exact constant (Classical.choose represented) a (Classical.choose_spec represented)

theorem fiber_constant_integer_value_unrepresented (tag : A → B) (weight : A → Int) (b : B)
    (missing : ¬ ∃ a, tag a = b) : fiberConstantIntegerValue tag weight b = 0 := by
  unfold fiberConstantIntegerValue
  rw [dif_neg missing]

end ReducibleFlow.Formal

