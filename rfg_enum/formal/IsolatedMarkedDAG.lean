module
public import MarkedDAGOptionStatistics

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def isolatedMarkRelation (E : V → V → Prop) : Option V → Option V → Prop
  | some a, some b => E a b
  | _, _ => False

theorem isolated_mark_relation_acyclic {E : V → V → Prop} (acyclic : Acyclic E) :
    Acyclic (isolatedMarkRelation E) := by
  let layer : Sum Unit V → Sum Unit V → Prop := sourceLayerRelation E (fun _ _ => False)
  have layerAcyclic : Acyclic layer := (source_layer_acyclic_iff E (fun _ : Unit => fun _ => False)).mpr acyclic
  have same : transportedRelation optionSumRootLabels.symm layer = isolatedMarkRelation E := by
    funext a b
    cases a <;> cases b <;> rfl
  rw [← same]
  exact graph_iso_acyclic (transportedRelationIso optionSumRootLabels.symm layer) layerAcyclic

theorem isolated_mark_source (E : V → V → Prop) : Source (isolatedMarkRelation E) none := by
  intro a edge
  cases a <;> exact edge

theorem isolated_mark_sink (E : V → V → Prop) : Sink (isolatedMarkRelation E) none := by
  intro a edge
  cases a <;> exact edge

theorem isolated_mark_ordinary_source (E : V → V → Prop) (v : V) :
    Source (isolatedMarkRelation E) (some v) ↔ Source E v := by
  constructor
  · intro source a edge
    exact source (some a) edge
  · intro source a edge
    cases a with
    | none => exact edge
    | some a => exact source a edge

theorem isolated_mark_ordinary_sink (E : V → V → Prop) (v : V) :
    Sink (isolatedMarkRelation E) (some v) ↔ Sink E v := by
  constructor
  · intro sink a edge
    exact sink (some a) edge
  · intro sink a edge
    cases a with
    | none => exact edge
    | some a => exact sink a edge

theorem isolated_mark_source_count (vertices : FiniteListing V) (E : V → V → Prop) :
    selectionSize (optionListing vertices).elements (Source (isolatedMarkRelation E)) =
      1 + selectionSize vertices.elements (Source E) := by
  rw [selection_size_option_split, if_pos (isolated_mark_source E)]
  have flags : (fun v => Source (isolatedMarkRelation E) (some v)) = Source E :=
    funext (fun v => propext (isolated_mark_ordinary_source E v))
  rw [flags]

theorem isolated_mark_sink_count (vertices : FiniteListing V) (E : V → V → Prop) :
    selectionSize (optionListing vertices).elements (Sink (isolatedMarkRelation E)) =
      1 + selectionSize vertices.elements (Sink E) := by
  rw [selection_size_option_split, if_pos (isolated_mark_sink E)]
  have flags : (fun v => Sink (isolatedMarkRelation E) (some v)) = Sink E :=
    funext (fun v => propext (isolated_mark_ordinary_sink E v))
  rw [flags]

theorem isolated_mark_relation_roundtrip (E : Option V → Option V → Prop)
    (source : Source E none) (sink : Sink E none) :
    isolatedMarkRelation (fun a b => E (some a) (some b)) = E := by
  funext a b
  cases a with
  | none =>
    apply propext
    exact ⟨False.elim, fun edge => sink b edge⟩
  | some a =>
    cases b with
    | none =>
      apply propext
      exact ⟨False.elim, fun edge => source (some a) edge⟩
    | some b => rfl

abbrev IsolatedMarkedDAG (V : Type u) :=
  {graph : MarkedSinkDAG (Option V) none // Source graph.val.val none}

def removeIsolatedMarkedDAG (graph : IsolatedMarkedDAG V) : DAGraph V :=
  ⟨fun a b => graph.val.val.val (some a) (some b), by
    intro a b edge back
    exact graph.val.val.property (some a) (some b) edge (reach_map some (fun _ _ edge => edge) back)⟩

def adjoinIsolatedMarkedDAG (graph : DAGraph V) : IsolatedMarkedDAG V :=
  ⟨⟨⟨isolatedMarkRelation graph.val, isolated_mark_relation_acyclic graph.property⟩,
    isolated_mark_sink graph.val⟩, isolated_mark_source graph.val⟩

theorem remove_adjoin_isolated_marked_dag (graph : DAGraph V) :
    removeIsolatedMarkedDAG (adjoinIsolatedMarkedDAG graph) = graph := Subtype.ext rfl

theorem adjoin_remove_isolated_marked_dag (graph : IsolatedMarkedDAG V) :
    adjoinIsolatedMarkedDAG (removeIsolatedMarkedDAG graph) = graph :=
  Subtype.ext (Subtype.ext (Subtype.ext
    (isolated_mark_relation_roundtrip graph.val.val.val graph.property graph.val.property)))

def isolatedMarkedDAGLabels : LabelIso (IsolatedMarkedDAG V) (DAGraph V) where
  forward := removeIsolatedMarkedDAG
  backward := adjoinIsolatedMarkedDAG
  left_inverse := adjoin_remove_isolated_marked_dag
  right_inverse := remove_adjoin_isolated_marked_dag

noncomputable def isolatedMarkedDAGListing (vertices : FiniteListing V) : FiniteListing (IsolatedMarkedDAG V) :=
  subtypeListing (markedSinkDAGListing (optionListing vertices) none) _

theorem isolated_marked_dag_integer_sum (vertices : FiniteListing V) (weight : DAGraph V → Int) :
    ((isolatedMarkedDAGListing vertices).elements.map (fun graph => weight (removeIsolatedMarkedDAG graph))).sum =
      ((acyclicGraphListing vertices).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ isolatedMarkedDAGLabels _ weight (fun _ => rfl)

end ReducibleFlow.Formal

