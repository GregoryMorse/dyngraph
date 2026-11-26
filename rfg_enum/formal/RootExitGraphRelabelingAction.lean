module
public import RootExitIsomorphism

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def RootExitRelabelingStable (root exit : V) (family : (V → V → Prop) → Prop) : Prop :=
  ∀ labels : RootExitFixingLabelIso root exit, ∀ edges, family edges → family (transportedRelation labels.val edges)

def rootExitGraphRelabelingAction (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) :
    FiniteGroupAction (RootExitFixingLabelIso root exit) {edges : V → V → Prop // family edges} where
  one := (rootExitFixingLabelIsoPointAction root exit).one
  multiply := (rootExitFixingLabelIsoPointAction root exit).multiply
  inverse := (rootExitFixingLabelIsoPointAction root exit).inverse
  one_multiply := (rootExitFixingLabelIsoPointAction root exit).one_multiply
  multiply_one := (rootExitFixingLabelIsoPointAction root exit).multiply_one
  multiply_assoc := (rootExitFixingLabelIsoPointAction root exit).multiply_assoc
  inverse_multiply := (rootExitFixingLabelIsoPointAction root exit).inverse_multiply
  multiply_inverse := (rootExitFixingLabelIsoPointAction root exit).multiply_inverse
  act labels graph := ⟨transportedRelation labels.val graph.val, stable labels graph.val graph.property⟩
  one_act := fun _ => Subtype.ext rfl
  multiply_act := fun _ _ _ => Subtype.ext rfl

theorem root_exit_graph_action_fixed_iff (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) (labels : RootExitFixingLabelIso root exit)
    (graph : {edges // family edges}) :
    (rootExitGraphRelabelingAction root exit family stable).act labels graph = graph ↔
      PermutationInvariant labels.val graph.val := by
  constructor
  · intro fixed
    have edges := congrArg Subtype.val fixed
    intro first second
    have atForward := congrFun (congrFun edges (labels.val.forward first)) (labels.val.forward second)
    change graph.val (labels.val.backward (labels.val.forward first)) (labels.val.backward (labels.val.forward second)) =
      graph.val (labels.val.forward first) (labels.val.forward second) at atForward
    rw [labels.val.left_inverse, labels.val.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro invariant
    apply Subtype.ext
    funext first second
    apply propext
    have backwards := invariant (labels.val.backward first) (labels.val.backward second)
    rw [labels.val.right_inverse, labels.val.right_inverse] at backwards
    exact backwards

theorem root_exit_graph_action_orbit_relation (root exit : V) (family : (V → V → Prop) → Prop)
    (stable : RootExitRelabelingStable root exit family) (first second : {edges // family edges}) :
    (∃ labels, (rootExitGraphRelabelingAction root exit family stable).act labels first = second) ↔
      RootExitIsomorphic root exit first.val second.val := by
  constructor
  · rintro ⟨labels, transported⟩
    have edges := congrArg Subtype.val transported
    refine ⟨{
      forward := labels.val.forward
      backward := labels.val.backward
      left_inverse := labels.val.left_inverse
      right_inverse := labels.val.right_inverse
      edge_iff := ?_ }, labels.property⟩
    intro source target
    rw [← edges]
    exact (transportedRelationIso labels.val first.val).edge_iff source target
  · rintro ⟨iso, fixedRoot, fixedExit⟩
    let labels : RootExitFixingLabelIso root exit :=
      ⟨⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩, fixedRoot, fixedExit⟩
    refine ⟨labels, ?_⟩
    apply Subtype.ext
    funext source target
    exact propext (iso.symm.edge_iff source target).symm

end ReducibleFlow.Formal


