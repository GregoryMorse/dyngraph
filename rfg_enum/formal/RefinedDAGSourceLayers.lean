module
public import SourceLayerCounting
public import FlatStrongCounting
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem source_layer_right_source_iff (core : B → B → Prop) (cross : A → B → Prop) (b : B) :
    Source (sourceLayerRelation core cross) (.inr b) ↔ Source core b ∧ ∀ a, ¬ cross a b := by
  constructor
  · intro source
    exact ⟨fun a edge => source (.inr a) edge, fun a edge => source (.inl a) edge⟩
  · rintro ⟨source, missed⟩ vertex edge
    cases vertex with
    | inl a => exact missed a edge
    | inr a => exact source a edge

theorem source_layer_right_sink_iff (core : B → B → Prop) (cross : A → B → Prop) (b : B) :
    Sink (sourceLayerRelation core cross) (.inr b) ↔ Sink core b := by
  constructor
  · intro sink a edge
    exact sink (.inr a) edge
  · intro sink vertex edge
    cases vertex with
    | inl a => exact edge
    | inr a => exact sink a edge

theorem source_layer_left_sink_iff (core : B → B → Prop) (cross : A → B → Prop) (a : A) :
    Sink (sourceLayerRelation core cross) (.inl a) ↔ ∀ b, ¬ cross a b := by
  constructor
  · intro sink b edge
    exact sink (.inr b) edge
  · intro missed vertex edge
    cases vertex with
    | inl b => exact edge
    | inr b => exact missed b edge

abbrev ExactDAGSourceLayerGraph (A : Type u) (B : Type w) :=
  {E : Sum A B → Sum A B → Prop //
    Acyclic E ∧ (∀ a : A, Source E (.inl a)) ∧ (∀ b : B, ¬ Source E (.inr b))}

abbrev ExactDAGSourceLayerData (A : Type u) (B : Type w) :=
  {data : AcyclicSourceLayerData A B // ∀ b, Source data.fst.val b → ∃ a, data.snd (a, b)}

noncomputable def exactDAGSourceLayerGraphListing (first : FiniteListing A) (second : FiniteListing B) :
    FiniteListing (ExactDAGSourceLayerGraph A B) :=
  subtypeListing (relationListing (sumListing first second).elements (sumListing first second).complete) _

noncomputable def exactDAGSourceLayerDataListing (first : FiniteListing A) (second : FiniteListing B) :
    FiniteListing (ExactDAGSourceLayerData A B) :=
  subtypeListing (acyclicSourceLayerDataListing first second) _

noncomputable def exactDAGSourceLayerEncode (graph : ExactDAGSourceLayerGraph A B) :
    ExactDAGSourceLayerData A B :=
  ⟨sourceLayerEncode ⟨graph.val, graph.property.1, graph.property.2.1⟩, by
    intro b coreSource
    apply Classical.byContradiction
    intro noHit
    apply graph.property.2.2 b
    intro vertex edge
    cases vertex with
    | inl a => exact noHit ⟨a, edge⟩
    | inr a => exact coreSource a edge⟩

def exactDAGSourceLayerDecode (data : ExactDAGSourceLayerData A B) : ExactDAGSourceLayerGraph A B :=
  ⟨(sourceLayerDecode data.val).val, (sourceLayerDecode data.val).property.1,
    (sourceLayerDecode data.val).property.2, by
      intro b source
      obtain ⟨coreSource, missed⟩ := (source_layer_right_source_iff data.val.fst.val
        (fun a b => data.val.snd (a, b)) b).mp source
      obtain ⟨a, edge⟩ := data.property b coreSource
      exact missed a edge⟩

theorem exact_dag_source_layer_decode_encode (graph : ExactDAGSourceLayerGraph A B) :
    exactDAGSourceLayerDecode (exactDAGSourceLayerEncode graph) = graph :=
  Subtype.ext (source_layer_relation_roundtrip graph.val graph.property.2.1)

theorem exact_dag_source_layer_encode_decode (data : ExactDAGSourceLayerData A B) :
    exactDAGSourceLayerEncode (exactDAGSourceLayerDecode data) = data :=
  Subtype.ext (source_layer_encode_decode data.val)

noncomputable def exactDAGSourceLayerLabels : LabelIso (ExactDAGSourceLayerGraph A B) (ExactDAGSourceLayerData A B) where
  forward := exactDAGSourceLayerEncode
  backward := exactDAGSourceLayerDecode
  left_inverse := exact_dag_source_layer_decode_encode
  right_inverse := exact_dag_source_layer_encode_decode

theorem exact_dag_source_layer_graph_count (first : FiniteListing A) (second : FiniteListing B) :
    finiteCardinality ⟨exactDAGSourceLayerGraphListing first second⟩ =
      finiteCardinality ⟨exactDAGSourceLayerDataListing first second⟩ :=
  cardinality_bijection _ _ exactDAGSourceLayerEncode exactDAGSourceLayerDecode
    exact_dag_source_layer_decode_encode exact_dag_source_layer_encode_decode

theorem source_layer_sink_count (first : FiniteListing A) (second : FiniteListing B)
    (core : B → B → Prop) (cross : A → B → Prop) :
    selectionSize (sumListing first second).elements (Sink (sourceLayerRelation core cross)) =
      selectionSize first.elements (fun a => ∀ b, ¬ cross a b) + selectionSize second.elements (Sink core) := by
  have flags : Sink (sourceLayerRelation core cross) =
      Sum.elim (fun a => ∀ b, ¬ cross a b) (Sink core) := by
    funext vertex
    apply propext
    cases vertex with
    | inl a => exact source_layer_left_sink_iff core cross a
    | inr b => exact source_layer_right_sink_iff core cross b
  rw [flags, selection_size_marked_sum]

theorem exact_dag_source_layer_source_count (first : FiniteListing A) (second : FiniteListing B)
    (graph : ExactDAGSourceLayerGraph A B) :
    selectionSize (sumListing first second).elements (Source graph.val) = first.elements.length := by
  have flags : Source graph.val = Sum.elim (fun _ : A => True) (fun _ : B => False) := by
    funext vertex
    apply propext
    cases vertex with
    | inl a => exact ⟨fun _ => True.intro, fun _ => graph.property.2.1 a⟩
    | inr b => exact ⟨graph.property.2.2 b, False.elim⟩
  rw [flags, selection_size_marked_sum]
  simp only [selectionSize, decide_true, decide_false]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.filter_eq_nil_iff.mpr (fun _ _ => by simp),
    List.length_nil, Nat.add_zero]

end ReducibleFlow.Formal

