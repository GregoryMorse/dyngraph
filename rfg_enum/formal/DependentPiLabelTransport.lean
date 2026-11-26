module
public import EquivariantSectionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w}

def dependentPiReindexLabels (labels : LabelIso I J) (fiber : J → Type z) :
    LabelIso (∀ j, fiber j) (∀ i, fiber (labels.forward i)) where
  forward := dependentPiPullback labels fiber
  backward := dependentPiPushforward labels fiber
  left_inverse := dependent_pi_push_pull labels fiber
  right_inverse := dependent_pi_pull_push labels fiber

def dependentPiFiberwiseLabels {A : Type u} (first : A → Type w) (second : A → Type z)
    (labels : ∀ a, LabelIso (first a) (second a)) : LabelIso (∀ a, first a) (∀ a, second a) where
  forward data a := (labels a).forward (data a)
  backward data a := (labels a).backward (data a)
  left_inverse data := funext (fun a => (labels a).left_inverse (data a))
  right_inverse data := funext (fun a => (labels a).right_inverse (data a))

end ReducibleFlow.Formal

