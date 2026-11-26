module
public import LabelIso
public import SigmaCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {G : Type u} {X : Type v}

/-- Group laws and an action, with finiteness supplied by explicit listings. -/
structure FiniteGroupAction (G : Type u) (X : Type v) where
  one : G
  multiply : G → G → G
  inverse : G → G
  one_multiply : ∀ g, multiply one g = g
  multiply_one : ∀ g, multiply g one = g
  multiply_assoc : ∀ g h k, multiply (multiply g h) k = multiply g (multiply h k)
  inverse_multiply : ∀ g, multiply (inverse g) g = one
  multiply_inverse : ∀ g, multiply g (inverse g) = one
  act : G → X → X
  one_act : ∀ x, act one x = x
  multiply_act : ∀ g h x, act (multiply g h) x = act g (act h x)

theorem group_action_inverse_act (action : FiniteGroupAction G X) (g : G) (x : X) :
    action.act (action.inverse g) (action.act g x) = x := by
  rw [← action.multiply_act, action.inverse_multiply, action.one_act]

theorem group_action_act_inverse (action : FiniteGroupAction G X) (g : G) (x : X) :
    action.act g (action.act (action.inverse g) x) = x := by
  rw [← action.multiply_act, action.multiply_inverse, action.one_act]

def groupActionLabels (action : FiniteGroupAction G X) (g : G) : LabelIso X X where
  forward := action.act g
  backward := action.act (action.inverse g)
  left_inverse := group_action_inverse_act action g
  right_inverse := group_action_act_inverse action g

theorem group_action_right_inverse_cancel (action : FiniteGroupAction G X) (g h : G) :
    action.multiply (action.multiply g (action.inverse h)) h = g := by
  rw [action.multiply_assoc, action.inverse_multiply, action.multiply_one]

theorem group_action_right_cancel_inverse (action : FiniteGroupAction G X) (g h : G) :
    action.multiply (action.multiply g h) (action.inverse h) = g := by
  rw [action.multiply_assoc, action.multiply_inverse, action.multiply_one]

def groupActionOrbitSetoid (action : FiniteGroupAction G X) : Setoid X where
  r x y := ∃ g, action.act g x = y
  iseqv := {
    refl := fun x => ⟨action.one, action.one_act x⟩
    symm := by
      rintro x y ⟨g, same⟩
      exact ⟨action.inverse g, (congrArg (action.act (action.inverse g)) same).symm.trans
        (group_action_inverse_act action g x)⟩
    trans := by
      rintro x y z ⟨g, first⟩ ⟨h, second⟩
      exact ⟨action.multiply h g, (action.multiply_act h g x).trans
        ((congrArg (action.act h) first).trans second)⟩
  }

abbrev GroupActionOrbit (action : FiniteGroupAction G X) := Quotient (groupActionOrbitSetoid action)

def groupActionOrbitClass (action : FiniteGroupAction G X) (x : X) : GroupActionOrbit action :=
  Quotient.mk (groupActionOrbitSetoid action) x

theorem group_action_orbit_class_equal (action : FiniteGroupAction G X) (x y : X) :
    groupActionOrbitClass action x = groupActionOrbitClass action y ↔ ∃ g, action.act g x = y := by
  constructor
  · intro same
    exact Quotient.exact same
  · intro transported
    apply Quotient.sound
    exact transported

theorem group_action_orbit_of_action (action : FiniteGroupAction G X) (g : G) (x : X) :
    groupActionOrbitClass action (action.act g x) = groupActionOrbitClass action x :=
  ((group_action_orbit_class_equal action x (action.act g x)).mpr ⟨g, rfl⟩).symm

theorem group_action_inverse_transport (action : FiniteGroupAction G X) (g : G) (x y : X)
    (transport : action.act g x = y) : action.act (action.inverse g) y = x :=
  (congrArg (action.act (action.inverse g)) transport).symm.trans (group_action_inverse_act action g x)

noncomputable def groupActionOrbitListing (action : FiniteGroupAction G X) (objects : FiniteListing X) :
    FiniteListing (GroupActionOrbit action) := quotientListing objects (groupActionOrbitSetoid action)

abbrev GroupActionOrbitFiber (action : FiniteGroupAction G X) (orbit : GroupActionOrbit action) :=
  {x : X // groupActionOrbitClass action x = orbit}

noncomputable def groupActionOrbitFiberListing (action : FiniteGroupAction G X)
    (objects : FiniteListing X) (orbit : GroupActionOrbit action) : FiniteListing (GroupActionOrbitFiber action orbit) :=
  subtypeListing objects (fun x => groupActionOrbitClass action x = orbit)

end ReducibleFlow.Formal

