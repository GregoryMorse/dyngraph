module
public import AcyclicSourceLayers
public import WeightedRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

abbrev AcyclicGraph (V : Type u) := {E : V → V → Prop // Acyclic E}

noncomputable def acyclicGraphListing {V : Type u} (vertices : FiniteListing V) :
    FiniteListing (AcyclicGraph V) :=
  subtypeListing (relationListing vertices.elements vertices.complete) _

abbrev AcyclicSourceLayerGraph (A : Type u) (B : Type w) :=
  {E : Sum A B → Sum A B → Prop // Acyclic E ∧ ∀ a : A, Source E (.inl a)}

noncomputable def acyclicSourceLayerListing (first : FiniteListing A) (second : FiniteListing B) :
    FiniteListing (AcyclicSourceLayerGraph A B) :=
  subtypeListing (relationListing (sumListing first second).elements (sumListing first second).complete) _

abbrev AcyclicSourceLayerData (A : Type u) (B : Type w) := AcyclicGraph B × (A × B → Prop)

noncomputable def acyclicSourceLayerDataListing (first : FiniteListing A) (second : FiniteListing B) :
    FiniteListing (AcyclicSourceLayerData A B) :=
  productListing (acyclicGraphListing second)
    (predicateListing (productListing first second).elements (productListing first second).complete)

def sourceLayerEncode (graph : AcyclicSourceLayerGraph A B) : AcyclicSourceLayerData A B :=
  (⟨fun a b => graph.val (.inr a) (.inr b), by
    have same := source_layer_relation_roundtrip graph.val graph.property.2
    have layer : Acyclic (sourceLayerRelation
        (fun a b => graph.val (.inr a) (.inr b)) (fun a b => graph.val (.inl a) (.inr b))) :=
      same.symm ▸ graph.property.1
    exact (source_layer_acyclic_iff _ _).mp layer⟩,
    fun pair => graph.val (.inl pair.fst) (.inr pair.snd))

def sourceLayerDecode (data : AcyclicSourceLayerData A B) : AcyclicSourceLayerGraph A B :=
  ⟨sourceLayerRelation data.fst.val (fun a b => data.snd (a, b)),
    (source_layer_acyclic_iff _ _).mpr data.fst.property,
    source_layer_left_source _ _⟩

theorem source_layer_decode_encode (graph : AcyclicSourceLayerGraph A B) :
    sourceLayerDecode (sourceLayerEncode graph) = graph :=
  Subtype.ext (source_layer_relation_roundtrip graph.val graph.property.2)

theorem source_layer_encode_decode (data : AcyclicSourceLayerData A B) :
    sourceLayerEncode (sourceLayerDecode data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · funext pair
    rfl

theorem acyclic_source_layer_graph_count (first : FiniteListing A) (second : FiniteListing B) :
    finiteCardinality ⟨acyclicSourceLayerListing first second⟩ =
      finiteCardinality ⟨acyclicGraphListing second⟩ *
        2 ^ (first.elements.length * second.elements.length) := by
  rw [cardinality_bijection _ ⟨acyclicSourceLayerDataListing first second⟩
    sourceLayerEncode sourceLayerDecode source_layer_decode_encode source_layer_encode_decode,
    cardinality_product ⟨acyclicGraphListing second⟩
      ⟨predicateListing (productListing first second).elements (productListing first second).complete⟩,
    cardinality_predicates (productListing first second)]
  rw [show (productListing first second).elements.length =
    first.elements.length * second.elements.length from listProduct_length _ _]

end ReducibleFlow.Formal

