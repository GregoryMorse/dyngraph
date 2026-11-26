module
public import CoverDegreeCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SingleSourceLayerData (V : Type u) := Sigma (fun core : DAGraph V => CoverPredicate (Source core.val))

def unitSourceColumnsToCover (data : ExactDAGSourceColumns Unit V) : SingleSourceLayerData V :=
  ⟨data.fst, ⟨fun v => data.snd.val () v, fun v source => by
    obtain ⟨a, hit⟩ := data.snd.property v source
    cases a
    exact hit⟩⟩

def sourceCoverToUnitColumns (data : SingleSourceLayerData V) : ExactDAGSourceColumns Unit V :=
  ⟨data.fst, ⟨fun _ v => data.snd.val v, fun v source => ⟨(), data.snd.property v source⟩⟩⟩

theorem unit_source_columns_cover_columns (data : ExactDAGSourceColumns Unit V) :
    sourceCoverToUnitColumns (unitSourceColumnsToCover data) = data := by
  rcases data with ⟨core, edges, hit⟩
  apply congrArg (Sigma.mk core)
  apply Subtype.ext
  funext a v
  cases a
  rfl

theorem source_cover_columns_cover (data : SingleSourceLayerData V) :
    unitSourceColumnsToCover (sourceCoverToUnitColumns data) = data := by
  rcases data with ⟨core, edges, hit⟩
  rfl

def unitSourceColumnsCoverLabels : LabelIso (ExactDAGSourceColumns Unit V) (SingleSourceLayerData V) where
  forward := unitSourceColumnsToCover
  backward := sourceCoverToUnitColumns
  left_inverse := unit_source_columns_cover_columns
  right_inverse := source_cover_columns_cover

noncomputable def singleSourceLayerLabels :
    LabelIso (ExactDAGSourceLayerGraph Unit V) (SingleSourceLayerData V) :=
  exactDAGSourceColumnsLabels.trans unitSourceColumnsCoverLabels

noncomputable def singleSourceLayerDataListing (vertices : FiniteListing V) :
    FiniteListing (SingleSourceLayerData V) :=
  sigmaListing (acyclicGraphListing vertices) (fun core => coverPredicateListing vertices (Source core.val))

noncomputable def singleSourceLayerDegree (vertices : FiniteListing V)
    (graph : ExactDAGSourceLayerGraph Unit V) : Nat :=
  selectionSize (sumListing unitListing vertices).elements (fun v => graph.val (.inl ()) v)

theorem single_source_layer_degree (vertices : FiniteListing V) (graph : ExactDAGSourceLayerGraph Unit V) :
    singleSourceLayerDegree vertices graph =
      selectionSize vertices.elements (singleSourceLayerLabels.forward graph).snd.val := by
  have flags : (fun v => graph.val (.inl ()) v) =
      Sum.elim (fun _ : Unit => False) (singleSourceLayerLabels.forward graph).snd.val := by
    funext v
    apply propext
    cases v with
    | inl a =>
      cases a
      exact ⟨graph.property.2.1 () (.inl ()), False.elim⟩
    | inr b => rfl
  unfold singleSourceLayerDegree
  rw [flags, selection_size_marked_sum]
  simp [selectionSize, unitListing]

theorem single_source_layer_sink_count (vertices : FiniteListing V) (anchor : V)
    (graph : ExactDAGSourceLayerGraph Unit V) :
    selectionSize (sumListing unitListing vertices).elements (Sink graph.val) =
      selectionSize vertices.elements (Sink (singleSourceLayerLabels.forward graph).fst.val) := by
  have count := exact_source_columns_sink_count unitListing vertices graph
  let data := exactDAGSourceColumnsLabels.forward graph
  obtain ⟨source, isSource⟩ := finite_acyclic_has_source vertices data.fst.property ⟨anchor⟩
  obtain ⟨a, hit⟩ := data.snd.property source isSource
  have flags : matrixIsolatedRows data.snd = fun _ : Unit => False := by
    funext row
    apply propext
    constructor
    · intro isolated
      cases row
      cases a
      exact isolated source hit
    · exact False.elim
  change selectionSize (sumListing unitListing vertices).elements (Sink graph.val) =
    selectionSize unitListing.elements (matrixIsolatedRows data.snd) +
      selectionSize vertices.elements (Sink data.fst.val) at count
  rw [flags] at count
  simp only [selectionSize, unitListing, decide_false, List.filter_cons, Bool.false_eq_true,
    List.filter_nil, if_false, List.length_nil, Nat.zero_add] at count
  exact count

theorem single_source_layer_weighted_sum (vertices : FiniteListing V) (anchor : V) (weight : Nat → Nat → Int) :
    ((exactDAGSourceLayerGraphListing unitListing vertices).elements.map (fun graph =>
      weight (singleSourceLayerDegree vertices graph)
        (selectionSize (sumListing unitListing vertices).elements (Sink graph.val)))).sum =
      ((singleSourceLayerDataListing vertices).elements.map (fun data =>
        weight (selectionSize vertices.elements data.snd.val) (selectionSize vertices.elements (Sink data.fst.val)))).sum :=
  weighted_sum_relabel_integer _ _ singleSourceLayerLabels _ _ (fun graph => by
    rw [single_source_layer_degree, single_source_layer_sink_count vertices anchor])

abbrev FixedSingleSourceDAG (V : Type u) :=
  {graph : DAGraph (Sum Unit V) // ∀ v, Source graph.val v ↔ v = .inl ()}

def exactLayerToSingleSource (graph : ExactDAGSourceLayerGraph Unit V) : FixedSingleSourceDAG V :=
  ⟨⟨graph.val, graph.property.1⟩, by
    intro v
    cases v with
    | inl a => cases a; exact ⟨fun _ => rfl, fun _ => graph.property.2.1 ()⟩
    | inr b => exact ⟨fun source => False.elim (graph.property.2.2 b source), fun same => by cases same⟩⟩

def singleSourceToExactLayer (graph : FixedSingleSourceDAG V) : ExactDAGSourceLayerGraph Unit V :=
  ⟨graph.val.val, graph.val.property,
    (fun a => by cases a; exact (graph.property (.inl ())).mpr rfl),
    (fun b source => by have same := (graph.property (.inr b)).mp source; cases same)⟩

def fixedSingleSourceLabels : LabelIso (ExactDAGSourceLayerGraph Unit V) (FixedSingleSourceDAG V) where
  forward := exactLayerToSingleSource
  backward := singleSourceToExactLayer
  left_inverse := fun _ => rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

end ReducibleFlow.Formal

