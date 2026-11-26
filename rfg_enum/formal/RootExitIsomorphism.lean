module
public import RootedSourceIsomorphism
public import RootExitRelabelingGroups

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def RootExitIsomorphic (root exit : V) (edges target : V → V → Prop) : Prop :=
  ∃ labels : GraphIso edges target, labels.forward root = root ∧ labels.forward exit = exit

theorem root_exit_iso_refl (root exit : V) (edges : V → V → Prop) :
    RootExitIsomorphic root exit edges edges := ⟨GraphIso.refl edges, rfl, rfl⟩

theorem root_exit_iso_symm {root exit : V} {edges target : V → V → Prop}
    (related : RootExitIsomorphic root exit edges target) : RootExitIsomorphic root exit target edges := by
  obtain ⟨labels, fixedRoot, fixedExit⟩ := related
  refine ⟨labels.symm, ?_, ?_⟩
  · change labels.backward root = root
    have same := congrArg labels.backward fixedRoot
    simpa only [labels.left_inverse] using same.symm
  · change labels.backward exit = exit
    have same := congrArg labels.backward fixedExit
    simpa only [labels.left_inverse] using same.symm

theorem root_exit_iso_trans {root exit : V} {edges middle target : V → V → Prop}
    (first : RootExitIsomorphic root exit edges middle) (second : RootExitIsomorphic root exit middle target) :
    RootExitIsomorphic root exit edges target := by
  obtain ⟨firstLabels, firstRoot, firstExit⟩ := first
  obtain ⟨secondLabels, secondRoot, secondExit⟩ := second
  refine ⟨firstLabels.trans secondLabels, ?_, ?_⟩
  · change secondLabels.forward (firstLabels.forward root) = root
    rw [firstRoot, secondRoot]
  · change secondLabels.forward (firstLabels.forward exit) = exit
    rw [firstExit, secondExit]

def rootExitFamilySetoid (root exit : V) (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => RootExitIsomorphic root exit first.val second.val
  iseqv := ⟨fun graph => root_exit_iso_refl root exit graph.val, root_exit_iso_symm, root_exit_iso_trans⟩

theorem graph_iso_sink {edges : V → V → Prop} {target : W → W → Prop}
    (labels : GraphIso edges target) {sink : V} (noExit : Sink edges sink) :
    Sink target (labels.forward sink) := by
  intro vertex edge
  have original := (labels.symm.edge_iff (labels.forward sink) vertex).mp edge
  change edges (labels.backward (labels.forward sink)) (labels.backward vertex) at original
  rw [labels.left_inverse] at original
  exact noExit (labels.backward vertex) original

theorem sink_coflow_isomorphism_fixes_sink {edges target : V → V → Prop} {sink : V}
    (labels : GraphIso edges target) (noExit : Sink edges sink) (coflow : ∀ vertex, Reach target vertex sink) :
    labels.forward sink = sink :=
  (reach_from_sink_eq (graph_iso_sink labels noExit) (coflow (labels.forward sink))).symm

theorem source_sink_plain_isomorphic_iff {edges target : V → V → Prop} {root sink : V}
    (source : Source edges root) (flow : Flow target root) (noExit : Sink edges sink)
    (coflow : ∀ vertex, Reach target vertex sink) :
    Nonempty (GraphIso edges target) ↔ RootExitIsomorphic root sink edges target := by
  constructor
  · intro ⟨labels⟩
    exact ⟨labels, source_flow_isomorphism_fixes_root labels source flow,
      sink_coflow_isomorphism_fixes_sink labels noExit coflow⟩
  · intro ⟨labels, _, _⟩
    exact ⟨labels⟩

def canonicalSourceSinkClassLabels (root sink : V) (family : (V → V → Prop) → Prop)
    (canonical : ∀ edges, family edges →
      Source edges root ∧ Flow edges root ∧ Sink edges sink ∧ ∀ vertex, Reach edges vertex sink) :
    LabelIso (Quotient (graphFamilyPlainSetoid family)) (Quotient (rootExitFamilySetoid root sink family)) where
  forward := Quotient.lift (fun graph => Quotient.mk (rootExitFamilySetoid root sink family) graph) (by
    intro first second related
    apply Quotient.sound
    exact (source_sink_plain_isomorphic_iff (canonical first.val first.property).1
      (canonical second.val second.property).2.1 (canonical first.val first.property).2.2.1
      (canonical second.val second.property).2.2.2).mp related)
  backward := Quotient.lift (fun graph => Quotient.mk (graphFamilyPlainSetoid family) graph) (by
    intro first second related
    apply Quotient.sound
    obtain ⟨labels, _, _⟩ := related
    exact ⟨labels⟩)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

end ReducibleFlow.Formal

