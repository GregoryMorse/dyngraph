module
public import MarkedSourceCoverKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev MarkedSingleSourceLayerData (V : Type u) (r : V) :=
  Sigma (fun core : MarkedSinkDAG V r => CoverPredicate (Source core.val.val))

def unitMarkedColumnsToCover (r : V) (data : ExactMarkedSourceColumns Unit V r) :
    MarkedSingleSourceLayerData V r :=
  ⟨data.fst, ⟨fun v => data.snd.val () v, fun v source => by
    obtain ⟨a, hit⟩ := data.snd.property v source
    cases a
    exact hit⟩⟩

def markedCoverToUnitColumns (r : V) (data : MarkedSingleSourceLayerData V r) :
    ExactMarkedSourceColumns Unit V r :=
  ⟨data.fst, ⟨fun _ v => data.snd.val v, fun v source => ⟨(), data.snd.property v source⟩⟩⟩

theorem unit_marked_columns_cover_columns (r : V) (data : ExactMarkedSourceColumns Unit V r) :
    markedCoverToUnitColumns r (unitMarkedColumnsToCover r data) = data := by
  rcases data with ⟨core, edges, covered⟩
  apply congrArg (Sigma.mk core)
  apply Subtype.ext
  funext a v
  cases a
  rfl

theorem marked_cover_columns_cover (r : V) (data : MarkedSingleSourceLayerData V r) :
    unitMarkedColumnsToCover r (markedCoverToUnitColumns r data) = data := by
  rcases data with ⟨core, edges, covered⟩
  rfl

def unitMarkedColumnsCoverLabels (r : V) :
    LabelIso (ExactMarkedSourceColumns Unit V r) (MarkedSingleSourceLayerData V r) where
  forward := unitMarkedColumnsToCover r
  backward := markedCoverToUnitColumns r
  left_inverse := unit_marked_columns_cover_columns r
  right_inverse := marked_cover_columns_cover r

noncomputable def markedSingleSourceLayerLabels (r : V) :
    LabelIso (ExactMarkedSourceLayerGraph Unit V r) (MarkedSingleSourceLayerData V r) :=
  (exactMarkedSourceColumnsLabels r).trans (unitMarkedColumnsCoverLabels r)

noncomputable def markedSingleSourceLayerDataListing (vertices : FiniteListing V) (r : V) :
    FiniteListing (MarkedSingleSourceLayerData V r) :=
  sigmaListing (markedSinkDAGListing vertices r)
    (fun core => coverPredicateListing vertices (Source core.val.val))

abbrev FixedSourceMarkedSinkDAG (V : Type u) (r : V) :=
  {graph : FixedSingleSourceDAG V // Sink graph.val.val (.inr r)}

def exactMarkedLayerToSingleSource (r : V) (graph : ExactMarkedSourceLayerGraph Unit V r) :
    FixedSourceMarkedSinkDAG V r :=
  ⟨exactLayerToSingleSource graph.val, graph.property⟩

def markedSingleSourceToExactLayer (r : V) (graph : FixedSourceMarkedSinkDAG V r) :
    ExactMarkedSourceLayerGraph Unit V r :=
  ⟨singleSourceToExactLayer graph.val, graph.property⟩

def fixedMarkedSingleSourceLabels (r : V) :
    LabelIso (ExactMarkedSourceLayerGraph Unit V r) (FixedSourceMarkedSinkDAG V r) where
  forward := exactMarkedLayerToSingleSource r
  backward := markedSingleSourceToExactLayer r
  left_inverse := fun _ => rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))

noncomputable def fixedSourceMarkedSinkDAGListing (vertices : FiniteListing V) (r : V) :
    FiniteListing (FixedSourceMarkedSinkDAG V r) :=
  subtypeListing (fixedSingleSourceDAGListing vertices) _

theorem marked_single_source_layer_degree (vertices : FiniteListing V) (r : V)
    (graph : ExactMarkedSourceLayerGraph Unit V r) :
    singleSourceLayerDegree vertices graph.val =
      selectionSize vertices.elements ((markedSingleSourceLayerLabels r).forward graph).snd.val :=
  single_source_layer_degree vertices graph.val

theorem marked_single_source_layer_sink_count (vertices : FiniteListing V) (r : V)
    (graph : ExactMarkedSourceLayerGraph Unit V r) :
    selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val) =
      selectionSize vertices.elements (Sink ((markedSingleSourceLayerLabels r).forward graph).fst.val.val) :=
  single_source_layer_sink_count vertices r graph.val

theorem selected_only_mark_iff_target (chosen : Option V → Prop) :
    SelectedOnlyMark chosen ↔ chosen none ∧ ∀ b, chosen b → b = none := by
  constructor
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    intro b edge
    cases b with
    | none => rfl
    | some v => exact False.elim (only v edge)
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    intro v edge
    have impossible := only (some v) edge
    cases impossible

theorem marked_single_source_layer_monopoly (_vertices : FiniteListing V)
    (graph : ExactMarkedSourceLayerGraph Unit (Option V) none) :
    decide (OnlyOutputNeighbor graph.val.val (.inr none) (.inl ())) =
      decide (SelectedOnlyMark ((markedSingleSourceLayerLabels none).forward graph).snd.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have only := source_layer_left_only_output
    (fun a b => graph.val.val (.inr a) (.inr b))
    (fun a b => graph.val.val (.inl a) (.inr b)) none ()
  rw [source_layer_relation_roundtrip graph.val.val graph.val.property.2.1] at only
  exact only.trans (selected_only_mark_iff_target
    ((markedSingleSourceLayerLabels none).forward graph).snd.val).symm

theorem marked_single_source_layer_weighted_sum (vertices : FiniteListing V)
    (weight : Nat → Nat → Nat → Bool → Nat → Bool → Int) :
    ((exactMarkedSourceLayerListing unitListing (optionListing vertices) none).elements.map (fun graph =>
      weight (singleSourceLayerDegree (optionListing vertices) graph.val)
        (selectionSize (sumListing unitListing (optionListing vertices)).elements (Sink graph.val.val))
        (graphInDegree (optionListing vertices) (fun a b => graph.val.val (.inr a) (.inr b)) none)
        (decide (graph.val.val (.inl ()) (.inr none)))
        (graphMonopolyCount (optionListing vertices) (fun a b => graph.val.val (.inr a) (.inr b)) none)
        (decide (OnlyOutputNeighbor graph.val.val (.inr none) (.inl ()))))).sum =
      ((markedSingleSourceLayerDataListing (optionListing vertices) none).elements.map (fun data =>
        weight (selectionSize (optionListing vertices).elements data.snd.val)
          (selectionSize (optionListing vertices).elements (Sink data.fst.val.val))
          (graphInDegree (optionListing vertices) data.fst.val.val none) (decide (data.snd.val none))
          (graphMonopolyCount (optionListing vertices) data.fst.val.val none)
          (decide (SelectedOnlyMark data.snd.val)))).sum :=
  weighted_sum_relabel_integer _ _ (markedSingleSourceLayerLabels none) _ _ (fun graph => by
    rw [marked_single_source_layer_degree, marked_single_source_layer_sink_count,
      marked_single_source_layer_monopoly vertices graph]
    rfl)

end ReducibleFlow.Formal

