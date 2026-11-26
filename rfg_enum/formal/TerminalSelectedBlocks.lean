module
public import TerminalGraphRelabeling
public import SubsetRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem graph_iso_deleted_scc {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (a b v : V) :
    DeletedSCC E a b v ↔ DeletedSCC F (iso.forward a) (iso.forward b) (iso.forward v) := by
  constructor
  · intro member
    exact ⟨fun same => member.1 (iso_injective iso same),
      (iso_reach_iff (iso.deleted a)).mp member.2.1,
      (iso_reach_iff (iso.deleted a)).mp member.2.2⟩
  · intro member
    exact ⟨fun same => member.1 (congrArg iso.forward same),
      (iso_reach_iff (iso.deleted a)).mpr member.2.1,
      (iso_reach_iff (iso.deleted a)).mpr member.2.2⟩

theorem graph_iso_deleted_scc_backward {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (a b : V) (v : W) :
    DeletedSCC F (iso.forward a) (iso.forward b) v ↔ DeletedSCC E a b (iso.backward v) := by
  have same := (graph_iso_deleted_scc iso a b (iso.backward v)).symm
  simpa only [iso.right_inverse] using same

abbrev SelectedBlockTerminalGraph (V : Type u) (a b : V) (S : V → Prop) :=
  {E : V → V → Prop // TwoRootTerminal E a b ∧
    ¬ Acyclic (deleteVertex E a) ∧ DeletedSCC E a b = S}

noncomputable def selectedBlockTerminalGraphListing (vertices : FiniteListing V)
    (a b : V) (S : V → Prop) : FiniteListing (SelectedBlockTerminalGraph V a b S) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def transportSelectedBlockTerminalGraph {a b : V} {c d : W}
    {S : V → Prop} {T : W → Prop} (labels : LabelIso V W) (target : FiniteListing W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (blocks : ∀ v, T (labels.forward v) ↔ S v) (graph : SelectedBlockTerminalGraph V a b S) :
    SelectedBlockTerminalGraph W c d T := by
  let iso := transportedRelationIso labels graph.val
  have terminal := graph_iso_two_root_terminal target iso graph.property.1
  refine ⟨transportedRelation labels graph.val, ?_, ?_, ?_⟩
  · simpa only [iso, transportedRelationIso, first, second] using terminal
  · intro flat
    have original := graph_iso_acyclic (iso.symm.deleted c) flat
    have root : iso.backward c = a := label_iso_backward_root labels first
    change Acyclic (deleteVertex graph.val (iso.backward c)) at original
    rw [root] at original
    exact graph.property.2.1 original
  · funext v
    apply propext
    have component := graph_iso_deleted_scc_backward iso a b v
    change DeletedSCC (transportedRelation labels graph.val) (labels.forward a) (labels.forward b) v ↔
      DeletedSCC graph.val a b (labels.backward v) at component
    rw [first, second, graph.property.2.2] at component
    have selected : T v ↔ S (labels.backward v) := by
      simpa only [labels.right_inverse] using blocks (labels.backward v)
    exact component.trans selected.symm

theorem selected_terminal_block_count_relabel {a b : V} {c d : W} {S : V → Prop} {T : W → Prop}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (blocks : ∀ v, T (labels.forward v) ↔ S v) :
    finiteCardinality ⟨selectedBlockTerminalGraphListing source a b S⟩ =
      finiteCardinality ⟨selectedBlockTerminalGraphListing target c d T⟩ := by
  have reverse : ∀ v, S (labels.backward v) ↔ T v := by
    intro v
    have same := (blocks (labels.backward v)).symm
    simpa only [labels.right_inverse] using same
  apply cardinality_bijection _ _
    (transportSelectedBlockTerminalGraph labels target first second blocks)
    (transportSelectedBlockTerminalGraph labels.symm source (label_iso_backward_root labels first)
      (label_iso_backward_root labels second) reverse)
  · intro graph
    exact Subtype.ext (transported_relation_roundtrip labels graph.val)
  · intro graph
    exact Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

theorem predicate_split_terminal_block (S : V → Prop) (v : V) :
    terminalPortBlock ((predicateLabelIso S).forward v) ↔ S v := by
  classical
  by_cases member : S v
  · simp [predicateLabelIso, predicateSplit, member, terminalPortBlock]
  · simp [predicateLabelIso, predicateSplit, member, terminalPortBlock]

/-- A block on the original labels is counted through the proved
two-port production bijection. Neither labels nor subsets are discarded. -/
theorem selected_terminal_block_count_split (vertices : FiniteListing V) {a b : V}
    (S : V → Prop) (outside : ¬ S a) (inside : S b) :
    finiteCardinality ⟨selectedBlockTerminalGraphListing vertices a b S⟩ =
      finiteCardinality ⟨fixedBlockTerminalGraphListing (subtypeListing vertices S)
        (subtypeListing vertices (fun v => ¬ S v)) ⟨a, outside⟩ ⟨b, inside⟩⟩ := by
  classical
  let labels := predicateLabelIso S
  have first : labels.forward a = Sum.inr ⟨a, outside⟩ := by
    simp [labels, predicateLabelIso, predicateSplit, outside]
  have second : labels.forward b = Sum.inl ⟨b, inside⟩ := by
    simp [labels, predicateLabelIso, predicateSplit, inside]
  exact selected_terminal_block_count_relabel vertices
    (sumListing (subtypeListing vertices S) (subtypeListing vertices (fun v => ¬ S v))) labels
    first second (predicate_split_terminal_block S)

end ReducibleFlow.Formal

