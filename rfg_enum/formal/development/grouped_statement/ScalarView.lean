module
public import Mathlib.SetTheory.Cardinal.Finite

/-! Explicit projection of equation-carrying scalars, also under function
binders. This is only subtype projection, not an arithmetic implementation. -/
@[expose] public section
namespace ReducibleFlow.Interface
universe u v w

class ScalarView (source : Sort u) (target : outParam (Sort v)) where
  project : source → target

instance subtypeScalarView {A : Sort u} {P : A → Prop} : ScalarView (Subtype P) A :=
  ⟨Subtype.val⟩

instance functionScalarView {A : Sort u} {B : A → Sort v} {C : A → Sort w}
    [∀ a, ScalarView (B a) (C a)] : ScalarView ((a : A) → B a) ((a : A) → C a) :=
  ⟨fun operation a => ScalarView.project (operation a)⟩

def scalarValue {A : Sort u} {B : Sort v} [ScalarView A B] (value : A) : B :=
  ScalarView.project value

end ReducibleFlow.Interface
