module
public import FiniteRelabelingGroups

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def RootedRelabelingStable (root : V) (family : (V → V → Prop) → Prop) : Prop :=
  ∀ labels : RootFixingLabelIso root, ∀ edges, family edges → family (transportedRelation labels.val edges)

def rootedGraphRelabelingAction (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) :
    FiniteGroupAction (RootFixingLabelIso root) {edges : V → V → Prop // family edges} where
  one := (rootFixingLabelIsoPointAction root).one
  multiply := (rootFixingLabelIsoPointAction root).multiply
  inverse := (rootFixingLabelIsoPointAction root).inverse
  one_multiply := (rootFixingLabelIsoPointAction root).one_multiply
  multiply_one := (rootFixingLabelIsoPointAction root).multiply_one
  multiply_assoc := (rootFixingLabelIsoPointAction root).multiply_assoc
  inverse_multiply := (rootFixingLabelIsoPointAction root).inverse_multiply
  multiply_inverse := (rootFixingLabelIsoPointAction root).multiply_inverse
  act labels graph := ⟨transportedRelation labels.val graph.val, stable labels graph.val graph.property⟩
  one_act := fun _ => Subtype.ext rfl
  multiply_act := fun _ _ _ => Subtype.ext rfl

theorem rooted_graph_action_fixed_iff (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) (labels : RootFixingLabelIso root) (graph : {edges // family edges}) :
    (rootedGraphRelabelingAction root family stable).act labels graph = graph ↔ PermutationInvariant labels.val graph.val := by
  constructor
  · intro fixed
    have edges := congrArg Subtype.val fixed
    intro a b
    have atForward := congrFun (congrFun edges (labels.val.forward a)) (labels.val.forward b)
    change graph.val (labels.val.backward (labels.val.forward a)) (labels.val.backward (labels.val.forward b)) =
      graph.val (labels.val.forward a) (labels.val.forward b) at atForward
    rw [labels.val.left_inverse, labels.val.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro invariant
    apply Subtype.ext
    funext a b
    apply propext
    have backwards := invariant (labels.val.backward a) (labels.val.backward b)
    rw [labels.val.right_inverse, labels.val.right_inverse] at backwards
    exact backwards

theorem rooted_graph_action_orbit_relation (root : V) (family : (V → V → Prop) → Prop)
    (stable : RootedRelabelingStable root family) (first second : {edges // family edges}) :
    (∃ labels, (rootedGraphRelabelingAction root family stable).act labels first = second) ↔
      RootedIsomorphic root first.val second.val := by
  constructor
  · rintro ⟨labels, transported⟩
    have edges := congrArg Subtype.val transported
    refine ⟨{
      forward := labels.val.forward
      backward := labels.val.backward
      left_inverse := labels.val.left_inverse
      right_inverse := labels.val.right_inverse
      edge_iff := ?_ }, labels.property⟩
    intro a b
    rw [← edges]
    exact (transportedRelationIso labels.val first.val).edge_iff a b
  · rintro ⟨iso, fixed⟩
    let labels : RootFixingLabelIso root :=
      ⟨⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩, fixed⟩
    refine ⟨labels, ?_⟩
    apply Subtype.ext
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

end ReducibleFlow.Formal


