module
public import RootExitGraphRelabelingAction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootExitGraphOrbitClassLabels (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) :
    LabelIso (GroupActionOrbit (rootExitGraphRelabelingAction root exit family stable))
      (Quotient (rootExitFamilySetoid root exit family)) where
  forward := Quotient.lift (fun graph => Quotient.mk (rootExitFamilySetoid root exit family) graph) (by
    intro first second related
    apply Quotient.sound
    exact (root_exit_graph_action_orbit_relation root exit family stable first second).mp related)
  backward := Quotient.lift (fun graph =>
    groupActionOrbitClass (rootExitGraphRelabelingAction root exit family stable) graph) (by
    intro first second related
    apply Quotient.sound
    exact (root_exit_graph_action_orbit_relation root exit family stable first second).mpr related)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

noncomputable def rootExitGraphFamilyOrbitListing (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) : FiniteListing (Quotient (rootExitFamilySetoid root exit family)) :=
  quotientListing (rootedGraphFamilyListing vertices family) (rootExitFamilySetoid root exit family)

def rootExitGraphFixedPointInvariantLabels (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) (labels : RootExitFixingLabelIso root exit) :
    LabelIso {graph : {edges // family edges} //
        (rootExitGraphRelabelingAction root exit family stable).act labels graph = graph}
      {graph : {edges // family edges} // PermutationInvariant labels.val graph.val} where
  forward graph := ⟨graph.val, (root_exit_graph_action_fixed_iff root exit family stable labels graph.val).mp graph.property⟩
  backward graph := ⟨graph.val, (root_exit_graph_action_fixed_iff root exit family stable labels graph.val).mpr graph.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem root_exit_graph_orbit_class_count (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family) :
    (groupActionOrbitListing (rootExitGraphRelabelingAction root exit family stable)
      (rootedGraphFamilyListing vertices family)).elements.length =
        (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length :=
  bijection_listing_length _ _ (rootExitGraphOrbitClassLabels root exit family stable).forward
    (rootExitGraphOrbitClassLabels root exit family stable).backward
    (rootExitGraphOrbitClassLabels root exit family stable).left_inverse
    (rootExitGraphOrbitClassLabels root exit family stable).right_inverse

theorem root_exit_graph_fixed_point_invariant_count (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family)
    (labels : RootExitFixingLabelIso root exit) :
    (groupActionFixedPointListing (rootExitGraphRelabelingAction root exit family stable)
      (rootedGraphFamilyListing vertices family) labels).elements.length =
        (rootedGraphInvariantListing vertices family labels.val).elements.length :=
  bijection_listing_length _ _ (rootExitGraphFixedPointInvariantLabels root exit family stable labels).forward
    (rootExitGraphFixedPointInvariantLabels root exit family stable labels).backward
    (rootExitGraphFixedPointInvariantLabels root exit family stable labels).left_inverse
    (rootExitGraphFixedPointInvariantLabels root exit family stable labels).right_inverse

theorem root_exit_graph_family_burnside_sum (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family) :
    ((rootExitFixingLabelIsoListing vertices root exit).elements.map (fun labels =>
      (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum =
        (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length *
          (rootExitFixingLabelIsoListing vertices root exit).elements.length := by
  have values := congrArg List.sum (List.map_congr_left
    (l := (rootExitFixingLabelIsoListing vertices root exit).elements) (fun labels _ =>
      root_exit_graph_fixed_point_invariant_count vertices root exit family stable labels))
  have counted := finite_group_burnside_sum (rootExitGraphRelabelingAction root exit family stable)
    (rootExitFixingLabelIsoListing vertices root exit) (rootedGraphFamilyListing vertices family)
  have classes := root_exit_graph_orbit_class_count vertices root exit family stable
  exact values.symm.trans (counted.trans
    (congrArg (fun count => count * (rootExitFixingLabelIsoListing vertices root exit).elements.length) classes))

theorem root_exit_graph_family_burnside_average (vertices : FiniteListing V) (root exit : V)
    (family : (V → V → Prop) → Prop) (stable : RootExitRelabelingStable root exit family) :
    (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length =
      ((rootExitFixingLabelIsoListing vertices root exit).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum /
          (rootExitFixingLabelIsoListing vertices root exit).elements.length := by
  rw [root_exit_graph_family_burnside_sum vertices root exit family stable]
  exact (Nat.mul_div_cancel _ (finite_group_listing_positive
    (rootExitGraphRelabelingAction root exit family stable) (rootExitFixingLabelIsoListing vertices root exit))).symm

theorem root_exit_graph_family_burnside_factorial_average (vertices : FiniteListing V)
    (root exit : V) (away : exit ≠ root) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) :
    (rootExitGraphFamilyOrbitListing vertices root exit family).elements.length =
      ((rootExitFixingLabelIsoListing vertices root exit).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices family labels.val).elements.length)).sum /
          Factorial (vertices.elements.length - 2) := by
  simpa only [root_exit_fixing_label_iso_listing_factorial vertices root exit away] using
    root_exit_graph_family_burnside_average vertices root exit family stable

theorem canonical_source_sink_plain_root_exit_class_count (vertices : FiniteListing V) (root sink : V)
    (family : (V → V → Prop) → Prop)
    (canonical : ∀ edges, family edges →
      Source edges root ∧ Flow edges root ∧ Sink edges sink ∧ ∀ vertex, Reach edges vertex sink) :
    (graphFamilyPlainOrbitListing vertices family).elements.length =
      (rootExitGraphFamilyOrbitListing vertices root sink family).elements.length :=
  bijection_listing_length _ _ (canonicalSourceSinkClassLabels root sink family canonical).forward
    (canonicalSourceSinkClassLabels root sink family canonical).backward
    (canonicalSourceSinkClassLabels root sink family canonical).left_inverse
    (canonicalSourceSinkClassLabels root sink family canonical).right_inverse

end ReducibleFlow.Formal


