module
public import MarkedDAGBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A B C D : Type u}

noncomputable def transportExactSourceLayer (first : LabelIso A C) (second : LabelIso B D)
    (graph : ExactDAGSourceLayerGraph A B) : ExactDAGSourceLayerGraph C D :=
  ⟨(transportDAG (sumLabelIso first second) ⟨graph.val, graph.property.1⟩).val,
    (transportDAG (sumLabelIso first second) ⟨graph.val, graph.property.1⟩).property, by
    intro a
    have source := transported_dag_source_at (sumLabelIso first second) ⟨graph.val, graph.property.1⟩ (.inl a)
    exact source.mpr (graph.property.2.1 (first.backward a)), by
    intro b source
    have old := (transported_dag_source_at (sumLabelIso first second)
      ⟨graph.val, graph.property.1⟩ (.inr b)).mp source
    exact graph.property.2.2 (second.backward b) old⟩

theorem exact_source_layer_transport_roundtrip (first : LabelIso A C) (second : LabelIso B D)
    (graph : ExactDAGSourceLayerGraph A B) :
    transportExactSourceLayer first.symm second.symm (transportExactSourceLayer first second graph) = graph :=
  Subtype.ext (transported_relation_roundtrip (sumLabelIso first second) graph.val)

noncomputable def transportExactMarkedSourceLayer (first : LabelIso A C) (second : LabelIso B D)
    (r : B) (s : D) (marks : second.forward r = s) (graph : ExactMarkedSourceLayerGraph A B r) :
    ExactMarkedSourceLayerGraph C D s :=
  ⟨transportExactSourceLayer first second graph.val, by
    have sink := (iso_sink_iff (transportedRelationIso (sumLabelIso first second) graph.val.val) (.inr r)).mp
      graph.property
    change Sink (transportedRelation (sumLabelIso first second) graph.val.val) (.inr (second.forward r)) at sink
    rw [marks] at sink
    exact sink⟩

theorem exact_marked_source_layer_transport_roundtrip (first : LabelIso A C) (second : LabelIso B D)
    (r : B) (s : D) (marks : second.forward r = s) (graph : ExactMarkedSourceLayerGraph A B r) :
    transportExactMarkedSourceLayer first.symm second.symm s r (label_iso_backward_root second marks)
      (transportExactMarkedSourceLayer first second r s marks graph) = graph :=
  Subtype.ext (exact_source_layer_transport_roundtrip first second graph.val)

noncomputable def exactMarkedSourceLayerRelabelLabels (first : LabelIso A C) (second : LabelIso B D)
    (r : B) (s : D) (marks : second.forward r = s) :
    LabelIso (ExactMarkedSourceLayerGraph A B r) (ExactMarkedSourceLayerGraph C D s) where
  forward := transportExactMarkedSourceLayer first second r s marks
  backward := transportExactMarkedSourceLayer first.symm second.symm s r (label_iso_backward_root second marks)
  left_inverse := exact_marked_source_layer_transport_roundtrip first second r s marks
  right_inverse := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    exact transported_relation_roundtrip (sumLabelIso first second).symm graph.val.val

theorem exact_marked_layer_relabel_sink_count (left : FiniteListing A) (right : FiniteListing B)
    (leftTarget : FiniteListing C) (rightTarget : FiniteListing D)
    (first : LabelIso A C) (second : LabelIso B D) (r : B) (s : D) (marks : second.forward r = s)
    (graph : ExactMarkedSourceLayerGraph A B r) :
    selectionSize (sumListing left right).elements (Sink graph.val.val) =
      selectionSize (sumListing leftTarget rightTarget).elements
        (Sink (transportExactMarkedSourceLayer first second r s marks graph).val.val) :=
  transported_dag_sink_count (sumListing left right) (sumListing leftTarget rightTarget)
    (sumLabelIso first second) ⟨graph.val.val, graph.val.property.1⟩

theorem exact_marked_layer_relabel_indegree (left : FiniteListing A) (right : FiniteListing B)
    (leftTarget : FiniteListing C) (rightTarget : FiniteListing D)
    (first : LabelIso A C) (second : LabelIso B D) (r : B) (s : D) (marks : second.forward r = s)
    (graph : ExactMarkedSourceLayerGraph A B r) :
    graphInDegree (sumListing left right) graph.val.val (.inr r) =
      graphInDegree (sumListing leftTarget rightTarget)
        (transportExactMarkedSourceLayer first second r s marks graph).val.val (.inr s) := by
  have count := transported_dag_mark_indegree (sumListing left right) (sumListing leftTarget rightTarget)
    (sumLabelIso first second) ⟨graph.val.val, graph.val.property.1⟩ (.inr r)
  change graphInDegree (sumListing left right) graph.val.val (.inr r) =
    graphInDegree (sumListing leftTarget rightTarget) (transportedRelation (sumLabelIso first second) graph.val.val)
      (.inr (second.forward r)) at count
  rw [marks] at count
  exact count

theorem exact_marked_layer_relabel_monopoly (left : FiniteListing A) (right : FiniteListing B)
    (leftTarget : FiniteListing C) (rightTarget : FiniteListing D)
    (first : LabelIso A C) (second : LabelIso B D) (r : B) (s : D) (marks : second.forward r = s)
    (graph : ExactMarkedSourceLayerGraph A B r) :
    graphMonopolyCount (sumListing left right) graph.val.val (.inr r) =
      graphMonopolyCount (sumListing leftTarget rightTarget)
        (transportExactMarkedSourceLayer first second r s marks graph).val.val (.inr s) := by
  have count := transported_dag_mark_monopoly_count (sumListing left right) (sumListing leftTarget rightTarget)
    (sumLabelIso first second) ⟨graph.val.val, graph.val.property.1⟩ (.inr r)
  change graphMonopolyCount (sumListing left right) graph.val.val (.inr r) =
    graphMonopolyCount (sumListing leftTarget rightTarget) (transportedRelation (sumLabelIso first second) graph.val.val)
      (.inr (second.forward r)) at count
  rw [marks] at count
  exact count

theorem exact_marked_layer_relabel_integer_sum (left : FiniteListing A) (right : FiniteListing B)
    (leftTarget : FiniteListing C) (rightTarget : FiniteListing D)
    (first : LabelIso A C) (second : LabelIso B D) (r : B) (s : D) (marks : second.forward r = s)
    (value : Nat → Nat → Nat → Int) :
    ((exactMarkedSourceLayerListing left right r).elements.map (fun graph =>
      value (selectionSize (sumListing left right).elements (Sink graph.val.val))
        (graphInDegree (sumListing left right) graph.val.val (.inr r))
        (graphMonopolyCount (sumListing left right) graph.val.val (.inr r)))).sum =
      ((exactMarkedSourceLayerListing leftTarget rightTarget s).elements.map (fun graph =>
        value (selectionSize (sumListing leftTarget rightTarget).elements (Sink graph.val.val))
          (graphInDegree (sumListing leftTarget rightTarget) graph.val.val (.inr s))
          (graphMonopolyCount (sumListing leftTarget rightTarget) graph.val.val (.inr s)))).sum := by
  apply weighted_sum_relabel_integer _ _ (exactMarkedSourceLayerRelabelLabels first second r s marks)
  intro graph
  rw [exact_marked_layer_relabel_sink_count left right leftTarget rightTarget first second r s marks graph,
    exact_marked_layer_relabel_indegree left right leftTarget rightTarget first second r s marks graph,
    exact_marked_layer_relabel_monopoly left right leftTarget rightTarget first second r s marks graph]
  rfl

end ReducibleFlow.Formal

