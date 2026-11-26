module
public import FiniteGroupAction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {G : Type u} {X : Type v}

theorem group_action_orbit_has_representative (action : FiniteGroupAction G X) (orbit : GroupActionOrbit action) :
    ∃ x, groupActionOrbitClass action x = orbit := by
  induction orbit using Quotient.inductionOn with
  | h x => exact ⟨x, rfl⟩

noncomputable def groupActionOrbitRepresentative (action : FiniteGroupAction G X) (orbit : GroupActionOrbit action) : X :=
  Classical.choose (group_action_orbit_has_representative action orbit)

theorem group_action_representative_class (action : FiniteGroupAction G X) (orbit : GroupActionOrbit action) :
    groupActionOrbitClass action (groupActionOrbitRepresentative action orbit) = orbit :=
  Classical.choose_spec (group_action_orbit_has_representative action orbit)

theorem group_action_orbit_fiber_transport_exists (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (point : GroupActionOrbitFiber action orbit) :
    ∃ g, action.act g (groupActionOrbitRepresentative action orbit) = point.val :=
  (group_action_orbit_class_equal action (groupActionOrbitRepresentative action orbit) point.val).mp
    ((group_action_representative_class action orbit).trans point.property.symm)

noncomputable def groupActionOrbitTransporter (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (point : GroupActionOrbitFiber action orbit) : G :=
  Classical.choose (group_action_orbit_fiber_transport_exists action orbit point)

theorem group_action_orbit_transporter_spec (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (point : GroupActionOrbitFiber action orbit) :
    action.act (groupActionOrbitTransporter action orbit point) (groupActionOrbitRepresentative action orbit) = point.val :=
  Classical.choose_spec (group_action_orbit_fiber_transport_exists action orbit point)

theorem group_action_inverse_orbit_transporter_spec (action : FiniteGroupAction G X)
    (orbit : GroupActionOrbit action) (point : GroupActionOrbitFiber action orbit) :
    action.act (action.inverse (groupActionOrbitTransporter action orbit point)) point.val =
      groupActionOrbitRepresentative action orbit :=
  group_action_inverse_transport action _ _ _ (group_action_orbit_transporter_spec action orbit point)

end ReducibleFlow.Formal


