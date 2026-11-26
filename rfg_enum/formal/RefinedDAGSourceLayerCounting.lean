module
public import RefinedDAGSourceLayers
public import IsolatedMatrixWeightedCounts
public import IntegerMarkedProducts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

abbrev ExactDAGSourceColumns (A : Type u) (B : Type w) :=
  Sigma (fun core : AcyclicGraph B => RequiredColumns A B (Source core.val))

def exactSourceDataToColumns (data : ExactDAGSourceLayerData A B) : ExactDAGSourceColumns A B :=
  ⟨data.val.fst, ⟨fun a b => data.val.snd (a, b), data.property⟩⟩

def exactSourceColumnsToData (data : ExactDAGSourceColumns A B) : ExactDAGSourceLayerData A B :=
  ⟨(data.fst, fun pair => data.snd.val pair.fst pair.snd), data.snd.property⟩

theorem exact_source_columns_data_columns (data : ExactDAGSourceColumns A B) :
    exactSourceDataToColumns (exactSourceColumnsToData data) = data := by
  rcases data with ⟨core, edges, covered⟩
  rfl

theorem exact_source_data_columns_data (data : ExactDAGSourceLayerData A B) :
    exactSourceColumnsToData (exactSourceDataToColumns data) = data := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext pair
    rfl

def exactSourceDataColumnsLabels : LabelIso (ExactDAGSourceLayerData A B) (ExactDAGSourceColumns A B) where
  forward := exactSourceDataToColumns
  backward := exactSourceColumnsToData
  left_inverse := exact_source_data_columns_data
  right_inverse := exact_source_columns_data_columns

noncomputable def exactDAGSourceColumnsLabels : LabelIso (ExactDAGSourceLayerGraph A B) (ExactDAGSourceColumns A B) :=
  exactDAGSourceLayerLabels.trans exactSourceDataColumnsLabels

noncomputable def exactDAGSourceColumnsListing (first : FiniteListing A) (second : FiniteListing B) :
    FiniteListing (ExactDAGSourceColumns A B) :=
  sigmaListing (acyclicGraphListing second) (fun core => requiredColumnsListing first second (Source core.val))

theorem exact_source_columns_sink_count (first : FiniteListing A) (second : FiniteListing B)
    (graph : ExactDAGSourceLayerGraph A B) :
    selectionSize (sumListing first second).elements (Sink graph.val) =
      selectionSize first.elements (matrixIsolatedRows ((exactDAGSourceColumnsLabels (A := A) (B := B)).forward graph).snd) +
        selectionSize second.elements (Sink ((exactDAGSourceColumnsLabels (A := A) (B := B)).forward graph).fst.val) := by
  have sinks := source_layer_sink_count first second
    (fun b c => graph.val (.inr b) (.inr c)) (fun a b => graph.val (.inl a) (.inr b))
  rw [source_layer_relation_roundtrip graph.val graph.property.2.1] at sinks
  exact sinks

theorem exact_dag_source_columns_integer_sum (first : FiniteListing A) (second : FiniteListing B)
    (weight : ExactDAGSourceColumns A B → Int) :
    ((exactDAGSourceLayerGraphListing first second).elements.map (fun graph =>
      weight (exactDAGSourceColumnsLabels.forward graph))).sum =
      ((exactDAGSourceColumnsListing first second).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ exactDAGSourceColumnsLabels _ weight (fun _ => rfl)

theorem exact_dag_source_layer_sink_weighted_sum (first : FiniteListing A) (second : FiniteListing B)
    (value : Nat → Int) :
    ((exactDAGSourceLayerGraphListing first second).elements.map (fun graph =>
      value (selectionSize (sumListing first second).elements (Sink graph.val)))).sum =
      ((acyclicGraphListing second).elements.map (fun core =>
        IntPrefixSum (first.elements.length + 1) (fun i => (Binomial first.elements.length i : Int) *
          (CoverageLiftNumber (first.elements.length - i)
            (second.elements.length - selectionSize second.elements (Source core.val))
              (selectionSize second.elements (Source core.val)) : Int) *
                value (i + selectionSize second.elements (Sink core.val))))).sum := by
  have weights := congrArg List.sum (List.map_congr_left
    (l := (exactDAGSourceLayerGraphListing first second).elements)
    (fun graph _ => congrArg value (exact_source_columns_sink_count first second graph)))
  refine weights.trans ?_
  rw [exact_dag_source_columns_integer_sum first second (fun data =>
    value (selectionSize first.elements (matrixIsolatedRows data.snd) +
      selectionSize second.elements (Sink data.fst.val)))]
  unfold exactDAGSourceColumnsListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  exact required_matrix_isolation_weighted_sum first second (Source core.val)
    (fun i => value (i + selectionSize second.elements (Sink core.val)))

end ReducibleFlow.Formal

