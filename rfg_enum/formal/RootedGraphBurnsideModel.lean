module
public import RootedGraphRelabelingAction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootedGraphOrbitClassLabels (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) :
    LabelIso (GroupActionOrbit (rootedGraphRelabelingAction root family stable)) (Quotient (rootedFamilySetoid root family)) where
  forward := Quotient.lift (fun graph => Quotient.mk (rootedFamilySetoid root family) graph) (by
    intro first second related
    apply Quotient.sound
    exact (rooted_graph_action_orbit_relation root family stable first second).mp related)
  backward := Quotient.lift (fun graph =>
    groupActionOrbitClass (rootedGraphRelabelingAction root family stable) graph) (by
    intro first second related
    apply Quotient.sound
    exact (rooted_graph_action_orbit_relation root family stable first second).mpr related)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

noncomputable def rootedGraphFamilyListing (vertices : FiniteListing V) (family : (V → V → Prop) → Prop) :
    FiniteListing {edges // family edges} :=
  subtypeListing (relationListing vertices.elements vertices.complete) family

noncomputable def rootedGraphFamilyOrbitListing (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) : FiniteListing (Quotient (rootedFamilySetoid root family)) :=
  quotientListing (rootedGraphFamilyListing vertices family) (rootedFamilySetoid root family)

noncomputable def rootedGraphInvariantListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) (labels : LabelIso V V) :
    FiniteListing {graph : {edges // family edges} // PermutationInvariant labels graph.val} :=
  subtypeListing (rootedGraphFamilyListing vertices family) (fun graph => PermutationInvariant labels graph.val)

def rootedGraphFixedPointInvariantLabels (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) (labels : RootFixingLabelIso root) :
    LabelIso {graph : {edges // family edges} // (rootedGraphRelabelingAction root family stable).act labels graph = graph}
      {graph : {edges // family edges} // PermutationInvariant labels.val graph.val} where
  forward graph := ⟨graph.val, (rooted_graph_action_fixed_iff root family stable labels graph.val).mp graph.property⟩
  backward graph := ⟨graph.val, (rooted_graph_action_fixed_iff root family stable labels graph.val).mpr graph.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem rooted_graph_orbit_class_count (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    (groupActionOrbitListing (rootedGraphRelabelingAction root family stable) (rootedGraphFamilyListing vertices family)).elements.length =
      (rootedGraphFamilyOrbitListing vertices root family).elements.length :=
  bijection_listing_length _ _ (rootedGraphOrbitClassLabels root family stable).forward
    (rootedGraphOrbitClassLabels root family stable).backward (rootedGraphOrbitClassLabels root family stable).left_inverse
    (rootedGraphOrbitClassLabels root family stable).right_inverse

theorem rooted_graph_fixed_point_invariant_count (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) (labels : RootFixingLabelIso root) :
    (groupActionFixedPointListing (rootedGraphRelabelingAction root family stable)
      (rootedGraphFamilyListing vertices family) labels).elements.length =
        (rootedGraphInvariantListing vertices family labels.val).elements.length :=
  bijection_listing_length _ _ (rootedGraphFixedPointInvariantLabels root family stable labels).forward
    (rootedGraphFixedPointInvariantLabels root family stable labels).backward
    (rootedGraphFixedPointInvariantLabels root family stable labels).left_inverse
    (rootedGraphFixedPointInvariantLabels root family stable labels).right_inverse

theorem rooted_graph_family_burnside_sum (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
      (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum =
        (rootedGraphFamilyOrbitListing vertices root family).elements.length *
          (rootFixingLabelIsoListing vertices root).elements.length := by
  have values := congrArg List.sum (List.map_congr_left
    (l := (rootFixingLabelIsoListing vertices root).elements) (fun labels _ =>
      rooted_graph_fixed_point_invariant_count vertices root family stable labels))
  have counted := finite_group_burnside_sum (rootedGraphRelabelingAction root family stable)
    (rootFixingLabelIsoListing vertices root) (rootedGraphFamilyListing vertices family)
  have classes := rooted_graph_orbit_class_count vertices root family stable
  exact values.symm.trans (counted.trans
    (congrArg (fun count => count * (rootFixingLabelIsoListing vertices root).elements.length) classes))

theorem rooted_graph_family_burnside_average (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop) (stable : RootedRelabelingStable root family) :
    (rootedGraphFamilyOrbitListing vertices root family).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum /
          (rootFixingLabelIsoListing vertices root).elements.length := by
  rw [rooted_graph_family_burnside_sum vertices root family stable]
  exact (Nat.mul_div_cancel _ (finite_group_listing_positive
    (rootedGraphRelabelingAction root family stable) (rootFixingLabelIsoListing vertices root))).symm

end ReducibleFlow.Formal

