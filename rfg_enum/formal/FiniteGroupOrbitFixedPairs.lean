module
public import FiniteGroupOrbitRepresentatives

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {G : Type u} {X : Type v}

abbrev GroupActionOrbitFixedPair (action : FiniteGroupAction G X) (orbit : GroupActionOrbit action) :=
  Sigma (fun point : GroupActionOrbitFiber action orbit => {g : G // action.act g point.val = point.val})

noncomputable def groupActionOrbitFixedPairForward (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (g : G) : GroupActionOrbitFixedPair action orbit := by
  let point : GroupActionOrbitFiber action orbit :=
    ⟨action.act g (groupActionOrbitRepresentative action orbit),
      (group_action_orbit_of_action action g (groupActionOrbitRepresentative action orbit)).trans
        (group_action_representative_class action orbit)⟩
  refine ⟨point, ⟨action.multiply g (action.inverse (groupActionOrbitTransporter action orbit point)), ?_⟩⟩
  rw [action.multiply_act, group_action_inverse_orbit_transporter_spec]

noncomputable def groupActionOrbitFixedPairBackward (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (pair : GroupActionOrbitFixedPair action orbit) : G :=
  action.multiply pair.snd.val (groupActionOrbitTransporter action orbit pair.fst)

theorem group_action_orbit_fixed_pair_back_point (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (pair : GroupActionOrbitFixedPair action orbit) :
    action.act (groupActionOrbitFixedPairBackward action orbit pair) (groupActionOrbitRepresentative action orbit) = pair.fst.val := by
  unfold groupActionOrbitFixedPairBackward
  rw [action.multiply_act, group_action_orbit_transporter_spec, pair.snd.property]

theorem group_action_orbit_fixed_pair_ext (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (first second : GroupActionOrbitFixedPair action orbit)
    (samePoint : first.fst = second.fst) (sameGroup : first.snd.val = second.snd.val) : first = second := by
  rcases first with ⟨firstPoint, firstGroup⟩
  rcases second with ⟨secondPoint, secondGroup⟩
  cases samePoint
  exact congrArg (Sigma.mk firstPoint) (Subtype.ext sameGroup)

theorem group_action_orbit_fixed_pair_left_inverse (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (g : G) :
    groupActionOrbitFixedPairBackward action orbit (groupActionOrbitFixedPairForward action orbit g) = g :=
  group_action_right_inverse_cancel action g
    (groupActionOrbitTransporter action orbit (groupActionOrbitFixedPairForward action orbit g).fst)

theorem group_action_orbit_fixed_pair_right_inverse (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (pair : GroupActionOrbitFixedPair action orbit) :
    groupActionOrbitFixedPairForward action orbit (groupActionOrbitFixedPairBackward action orbit pair) = pair := by
  have point : (groupActionOrbitFixedPairForward action orbit (groupActionOrbitFixedPairBackward action orbit pair)).fst = pair.fst :=
    Subtype.ext (group_action_orbit_fixed_pair_back_point action orbit pair)
  have group : (groupActionOrbitFixedPairForward action orbit (groupActionOrbitFixedPairBackward action orbit pair)).snd.val = pair.snd.val := by
    change action.multiply (action.multiply pair.snd.val (groupActionOrbitTransporter action orbit pair.fst))
      (action.inverse (groupActionOrbitTransporter action orbit
        (groupActionOrbitFixedPairForward action orbit (groupActionOrbitFixedPairBackward action orbit pair)).fst)) = pair.snd.val
    rw [point]
    exact group_action_right_cancel_inverse action _ _
  exact group_action_orbit_fixed_pair_ext action orbit _ pair point group

noncomputable def groupActionOrbitFixedPairLabels (action : FiniteGroupAction G X) (orbit : GroupActionOrbit action) :
    LabelIso G (GroupActionOrbitFixedPair action orbit) where
  forward := groupActionOrbitFixedPairForward action orbit
  backward := groupActionOrbitFixedPairBackward action orbit
  left_inverse := group_action_orbit_fixed_pair_left_inverse action orbit
  right_inverse := group_action_orbit_fixed_pair_right_inverse action orbit

noncomputable def groupActionOrbitFixedPairListing (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) (orbit : GroupActionOrbit action) :
    FiniteListing (GroupActionOrbitFixedPair action orbit) :=
  sigmaListing (groupActionOrbitFiberListing action objects orbit)
    (fun point => subtypeListing groups (fun g => action.act g point.val = point.val))

theorem group_action_orbit_fixed_pair_count (action : FiniteGroupAction G X)
    (groups : FiniteListing G) (objects : FiniteListing X) (orbit : GroupActionOrbit action) :
    (groupActionOrbitFixedPairListing action groups objects orbit).elements.length = groups.elements.length :=
  (bijection_listing_length groups (groupActionOrbitFixedPairListing action groups objects orbit)
    (groupActionOrbitFixedPairLabels action orbit).forward (groupActionOrbitFixedPairLabels action orbit).backward
    (groupActionOrbitFixedPairLabels action orbit).left_inverse (groupActionOrbitFixedPairLabels action orbit).right_inverse).symm

end ReducibleFlow.Formal

