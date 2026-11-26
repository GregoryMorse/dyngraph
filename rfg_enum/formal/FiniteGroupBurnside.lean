module
public import FiniteGroupOrbitFixedPairs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {G : Type u} {X : Type v}

abbrev GroupActionFixedPair (action : FiniteGroupAction G X) :=
  Sigma (fun g : G => {x : X // action.act g x = x})

abbrev GroupActionGroupedFixedPair (action : FiniteGroupAction G X) :=
  Sigma (fun orbit : GroupActionOrbit action => GroupActionOrbitFixedPair action orbit)

noncomputable def groupActionFixedPointListing (action : FiniteGroupAction G X)
    (objects : FiniteListing X) (g : G) : FiniteListing {x : X // action.act g x = x} :=
  subtypeListing objects (fun x => action.act g x = x)

noncomputable def groupActionFixedPairListing (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) : FiniteListing (GroupActionFixedPair action) :=
  sigmaListing groups (groupActionFixedPointListing action objects)

noncomputable def groupActionGroupedFixedPairListing (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) : FiniteListing (GroupActionGroupedFixedPair action) :=
  sigmaListing (groupActionOrbitListing action objects) (groupActionOrbitFixedPairListing action groups objects)

def groupActionFixedPairOrbitLabels (action : FiniteGroupAction G X) :
    LabelIso (GroupActionFixedPair action) (GroupActionGroupedFixedPair action) where
  forward pair := ⟨groupActionOrbitClass action pair.snd.val, ⟨⟨pair.snd.val, rfl⟩, ⟨pair.fst, pair.snd.property⟩⟩⟩
  backward pair := ⟨pair.snd.snd.val, ⟨pair.snd.fst.val, pair.snd.snd.property⟩⟩
  left_inverse := by
    rintro ⟨g, ⟨x, fixed⟩⟩
    rfl
  right_inverse := by
    rintro ⟨orbit, ⟨⟨x, belongs⟩, ⟨g, fixed⟩⟩⟩
    cases belongs
    rfl

noncomputable def groupActionGroupedFixedPairProductLabels (action : FiniteGroupAction G X) :
    LabelIso (GroupActionGroupedFixedPair action) (GroupActionOrbit action × G) where
  forward pair := ⟨pair.fst, (groupActionOrbitFixedPairLabels action pair.fst).backward pair.snd⟩
  backward pair := ⟨pair.fst, (groupActionOrbitFixedPairLabels action pair.fst).forward pair.snd⟩
  left_inverse := by
    rintro ⟨orbit, pair⟩
    exact congrArg (Sigma.mk orbit) ((groupActionOrbitFixedPairLabels action orbit).right_inverse pair)
  right_inverse := by
    rintro ⟨orbit, g⟩
    exact congrArg (fun h => (orbit, h)) ((groupActionOrbitFixedPairLabels action orbit).left_inverse g)

theorem group_action_fixed_pair_sum (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) :
    (groupActionFixedPairListing action groups objects).elements.length =
      (groups.elements.map (fun g => (groupActionFixedPointListing action objects g).elements.length)).sum :=
  listSigma_length groups.elements (fun g => (groupActionFixedPointListing action objects g).elements)

theorem group_action_grouped_fixed_pair_product (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) :
    (groupActionGroupedFixedPairListing action groups objects).elements.length =
      (groupActionOrbitListing action objects).elements.length * groups.elements.length := by
  have transported := bijection_listing_length (groupActionGroupedFixedPairListing action groups objects)
    (productListing (groupActionOrbitListing action objects) groups)
    (groupActionGroupedFixedPairProductLabels action).forward (groupActionGroupedFixedPairProductLabels action).backward
    (groupActionGroupedFixedPairProductLabels action).left_inverse (groupActionGroupedFixedPairProductLabels action).right_inverse
  exact transported.trans (listProduct_length (groupActionOrbitListing action objects).elements groups.elements)

/-- The exact scaled Burnside identity, with no division or rounding. -/
theorem finite_group_burnside_sum (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) :
    (groups.elements.map (fun g => (groupActionFixedPointListing action objects g).elements.length)).sum =
      (groupActionOrbitListing action objects).elements.length * groups.elements.length := by
  have transported := bijection_listing_length (groupActionFixedPairListing action groups objects)
    (groupActionGroupedFixedPairListing action groups objects)
    (groupActionFixedPairOrbitLabels action).forward (groupActionFixedPairOrbitLabels action).backward
    (groupActionFixedPairOrbitLabels action).left_inverse (groupActionFixedPairOrbitLabels action).right_inverse
  exact (group_action_fixed_pair_sum action groups objects).symm.trans
    (transported.trans (group_action_grouped_fixed_pair_product action groups objects))

theorem finite_group_listing_positive (action : FiniteGroupAction G X) (groups : FiniteListing G) :
    0 < groups.elements.length := by
  have identity := groups.complete action.one
  cases same : groups.elements with
  | nil => simp only [same, List.not_mem_nil] at identity
  | cons first rest => simp only [List.length_cons]; exact Nat.zero_lt_succ _

/-- The average is an exact integer because the preceding double count proves divisibility. -/
theorem finite_group_burnside_average (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) :
    (groupActionOrbitListing action objects).elements.length =
      (groups.elements.map (fun g => (groupActionFixedPointListing action objects g).elements.length)).sum /
        groups.elements.length := by
  rw [finite_group_burnside_sum]
  exact (Nat.mul_div_cancel _ (finite_group_listing_positive action groups)).symm

theorem finite_group_burnside_divisibility (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) :
    groups.elements.length ∣
      (groups.elements.map (fun g => (groupActionFixedPointListing action objects g).elements.length)).sum := by
  rw [finite_group_burnside_sum]
  exact ⟨(groupActionOrbitListing action objects).elements.length, Nat.mul_comm _ _⟩

end ReducibleFlow.Formal

