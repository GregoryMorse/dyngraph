module
public import ActualRootedFamilyBurnside
public import RootReturnCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem graph_iso_source {edges : V → V → Prop} {target : W → W → Prop}
    (labels : GraphIso edges target) {root : V} (source : Source edges root) :
    Source target (labels.forward root) := by
  intro vertex edge
  have original := (labels.symm.edge_iff vertex (labels.forward root)).mp edge
  change edges (labels.backward vertex) (labels.backward (labels.forward root)) at original
  rw [labels.left_inverse] at original
  exact source (labels.backward vertex) original

theorem source_flow_isomorphism_fixes_root {edges target : V → V → Prop} {root : V}
    (labels : GraphIso edges target) (source : Source edges root) (flow : Flow target root) :
    labels.forward root = root :=
  (source_reach_only (graph_iso_source labels source) (flow (labels.forward root))).symm

theorem source_flow_plain_isomorphic_iff {edges target : V → V → Prop} {root : V}
    (source : Source edges root) (flow : Flow target root) :
    Nonempty (GraphIso edges target) ↔ RootedIsomorphic root edges target := by
  constructor
  · intro ⟨labels⟩
    exact ⟨labels, source_flow_isomorphism_fixes_root labels source flow⟩
  · intro ⟨labels, _⟩
    exact ⟨labels⟩

def graphFamilyPlainSetoid (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨labels⟩ => ⟨labels.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

def sourceFamilyPlainRootedLabels (root : V) (family : (V → V → Prop) → Prop)
    (canonical : ∀ edges, family edges → Source edges root ∧ Flow edges root) :
    LabelIso (Quotient (graphFamilyPlainSetoid family)) (Quotient (rootedFamilySetoid root family)) where
  forward := Quotient.lift (fun graph => Quotient.mk (rootedFamilySetoid root family) graph) (by
    intro first second related
    apply Quotient.sound
    exact (source_flow_plain_isomorphic_iff (canonical first.val first.property).1
      (canonical second.val second.property).2).mp related)
  backward := Quotient.lift (fun graph => Quotient.mk (graphFamilyPlainSetoid family) graph) (by
    intro first second related
    apply Quotient.sound
    exact (source_flow_plain_isomorphic_iff (canonical first.val first.property).1
      (canonical second.val second.property).2).mpr related)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph => rfl

noncomputable def graphFamilyPlainOrbitListing (vertices : FiniteListing V)
    (family : (V → V → Prop) → Prop) : FiniteListing (Quotient (graphFamilyPlainSetoid family)) :=
  quotientListing (rootedGraphFamilyListing vertices family) (graphFamilyPlainSetoid family)

theorem source_family_plain_rooted_class_count (vertices : FiniteListing V) (root : V)
    (family : (V → V → Prop) → Prop)
    (canonical : ∀ edges, family edges → Source edges root ∧ Flow edges root) :
    (graphFamilyPlainOrbitListing vertices family).elements.length =
      (rootedGraphFamilyOrbitListing vertices root family).elements.length :=
  bijection_listing_length _ _ (sourceFamilyPlainRootedLabels root family canonical).forward
    (sourceFamilyPlainRootedLabels root family canonical).backward
    (sourceFamilyPlainRootedLabels root family canonical).left_inverse
    (sourceFamilyPlainRootedLabels root family canonical).right_inverse

theorem actual_loopless_source_plain_burnside_average (vertices : FiniteListing V) (root : V) :
    (graphFamilyPlainOrbitListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)).elements.length =
      ((rootFixingLabelIsoListing vertices root).elements.map (fun labels =>
        (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
          labels.val).elements.length)).sum / (rootFixingLabelIsoListing vertices root).elements.length :=
  (source_family_plain_rooted_class_count vertices root (fun edges => Loopless edges ∧ RootedSource root edges)
    (fun _ valid => ⟨valid.2.2, valid.2.1.1⟩)).trans (actual_loopless_source_burnside_average vertices root)

end ReducibleFlow.Formal


