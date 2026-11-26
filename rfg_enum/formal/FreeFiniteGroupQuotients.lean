module
public import FiniteGroupBurnside

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {G : Type u} {X : Type w}

def FreeFiniteGroupAction (action : FiniteGroupAction G X) : Prop :=
  ∀ g x, action.act g x = x → g = action.one

def freeGroupFixedPairLabels (action : FiniteGroupAction G X) (free : FreeFiniteGroupAction action) :
    LabelIso X (GroupActionFixedPair action) where
  forward := fun x => ⟨action.one, ⟨x, action.one_act x⟩⟩
  backward := fun pair => pair.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨g, x, fixed⟩
    have same := free g x fixed
    cases same
    rfl

/-- For a free action, every orbit has full group size. This is an
exact cardinality identity, obtained by the proved fixed-pair bijections. -/
theorem free_group_orbit_scaled_count (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) (free : FreeFiniteGroupAction action) :
    objects.elements.length = (groupActionOrbitListing action objects).elements.length * groups.elements.length := by
  let labels := freeGroupFixedPairLabels action free
  have pairs := bijection_listing_length objects (groupActionFixedPairListing action groups objects)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact pairs.trans ((group_action_fixed_pair_sum action groups objects).trans
    (finite_group_burnside_sum action groups objects))

theorem free_group_orbit_division_count (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) (free : FreeFiniteGroupAction action) :
    (groupActionOrbitListing action objects).elements.length = objects.elements.length / groups.elements.length := by
  rw [free_group_orbit_scaled_count action groups objects free]
  exact (Nat.mul_div_cancel _ (finite_group_listing_positive action groups)).symm

theorem free_group_orbit_divisibility (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) (free : FreeFiniteGroupAction action) :
    groups.elements.length ∣ objects.elements.length := by
  rw [free_group_orbit_scaled_count action groups objects free]
  exact ⟨(groupActionOrbitListing action objects).elements.length, Nat.mul_comm _ _⟩

end ReducibleFlow.Formal

