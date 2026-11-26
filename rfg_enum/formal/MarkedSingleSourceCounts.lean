module
public import MarkedSingleSourceLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def markedSingleSourceKey (vertices : FiniteListing V) (r : V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) (graph : FixedSourceMarkedSinkDAG V r) : Prop :=
  selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val.val (.inl ()) v) = d ∧
    selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val.val) = l ∧
    graphInDegree vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r = e ∧
    decide (graph.val.val.val (.inl ()) (.inr r)) = s ∧
    graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r = o ∧
    decide (OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ())) = q

noncomputable def MarkedSingleSourceCount (vertices : FiniteListing V) (r : V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) : Nat :=
  finiteCardinality ⟨subtypeListing (fixedSourceMarkedSinkDAGListing vertices r)
    (markedSingleSourceKey vertices r d l e s o q)⟩

noncomputable def MarkedSingleSourceNumber : Nat → Nat → Nat → Nat → Bool → Nat → Bool → Nat
  | 0, _, _, _, _, _, _ => 0
  | 1, _, _, _, _, _, _ => 0
  | n + 2, d, l, e, s, o, q => MarkedSingleSourceCount (optionListing (finListing n)) none d l e s o q

theorem marked_single_source_indicator_count (vertices : FiniteListing V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    ((exactMarkedSourceLayerListing unitListing (optionListing vertices) none).elements.map (fun graph =>
      if singleSourceLayerDegree (optionListing vertices) graph.val = d ∧
        selectionSize (sumListing unitListing (optionListing vertices)).elements (Sink graph.val.val) = l ∧
        graphInDegree (optionListing vertices) (fun a b => graph.val.val (.inr a) (.inr b)) none = e ∧
        decide (graph.val.val (.inl ()) (.inr none)) = s ∧
        graphMonopolyCount (optionListing vertices) (fun a b => graph.val.val (.inr a) (.inr b)) none = o ∧
        decide (OnlyOutputNeighbor graph.val.val (.inr none) (.inl ())) = q
      then (1 : Int) else 0)).sum =
      (MarkedSingleSourceCount (optionListing vertices) none d l e s o q : Int) := by
  have transported := weighted_sum_relabel_integer
    (exactMarkedSourceLayerListing unitListing (optionListing vertices) none)
    (fixedSourceMarkedSinkDAGListing (optionListing vertices) none)
    (fixedMarkedSingleSourceLabels none)
    (fun graph => if singleSourceLayerDegree (optionListing vertices) graph.val = d ∧
      selectionSize (sumListing unitListing (optionListing vertices)).elements (Sink graph.val.val) = l ∧
      graphInDegree (optionListing vertices) (fun a b => graph.val.val (.inr a) (.inr b)) none = e ∧
      decide (graph.val.val (.inl ()) (.inr none)) = s ∧
      graphMonopolyCount (optionListing vertices) (fun a b => graph.val.val (.inr a) (.inr b)) none = o ∧
      decide (OnlyOutputNeighbor graph.val.val (.inr none) (.inl ())) = q then (1 : Int) else 0)
    (fun graph => if markedSingleSourceKey (optionListing vertices) none d l e s o q graph then (1 : Int) else 0)
    (fun _ => by
      simp only [markedSingleSourceKey, singleSourceLayerDegree,
        fixedMarkedSingleSourceLabels, exactMarkedLayerToSingleSource, exactLayerToSingleSource]
      congr 1 <;> apply Subsingleton.elim)
  refine transported.trans ?_
  exact finite_listing_indicator_count_integer (fixedSourceMarkedSinkDAGListing (optionListing vertices) none) _

theorem marked_source_cover_weight_sum (vertices : FiniteListing V) (core : MarkedSinkDAG (Option V) none)
    (d : Nat) (s q : Bool) (active : Prop) [Decidable active] :
    ((coverPredicateListing (optionListing vertices) (Source core.val.val)).elements.map (fun cover =>
      if selectionSize (optionListing vertices).elements cover.val = d ∧ decide (cover.val none) = s ∧
        decide (SelectedOnlyMark cover.val) = q ∧ active then (1 : Int) else 0)).sum =
      (markedSourceCoverKernel (optionListing vertices).elements.length
        (selectionSize (optionListing vertices).elements (Source core.val.val))
        (graphInDegree (optionListing vertices) core.val.val none) d s q : Int) *
          (if active then (1 : Int) else 0) := by
  have pointwise : (fun cover : CoverPredicate (Source core.val.val) =>
      if selectionSize (optionListing vertices).elements cover.val = d ∧ decide (cover.val none) = s ∧
        decide (SelectedOnlyMark cover.val) = q ∧ active then (1 : Int) else 0) =
      (fun cover => (if selectionSize (optionListing vertices).elements cover.val = d ∧
        decide (cover.val none) = s ∧ decide (SelectedOnlyMark cover.val) = q then (1 : Int) else 0) *
          (if active then (1 : Int) else 0)) := by
    funext cover
    by_cases degree : selectionSize (optionListing vertices).elements cover.val = d <;>
      by_cases edge : decide (cover.val none) = s <;>
        by_cases only : decide (SelectedOnlyMark cover.val) = q <;>
          by_cases enabled : active <;> simp [degree, edge, only, enabled]
  rw [pointwise, sum_map_mul_right_integer, marked_source_cover_indicator_sum]

theorem marked_single_source_core_sum (vertices : FiniteListing V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    (MarkedSingleSourceCount (optionListing vertices) none d l e s o q : Int) =
      ((markedSinkDAGListing (optionListing vertices) none).elements.map (fun core =>
        (markedSourceCoverKernel (optionListing vertices).elements.length
          (selectionSize (optionListing vertices).elements (Source core.val.val))
          (graphInDegree (optionListing vertices) core.val.val none) d s q : Int) *
            (if selectionSize (optionListing vertices).elements (Sink core.val.val) = l ∧
              graphInDegree (optionListing vertices) core.val.val none = e ∧
              graphMonopolyCount (optionListing vertices) core.val.val none = o then (1 : Int) else 0))).sum := by
  rw [← marked_single_source_indicator_count,
    marked_single_source_layer_weighted_sum vertices (fun degree sinks indegree arrow monopoly only =>
      if degree = d ∧ sinks = l ∧ indegree = e ∧ arrow = s ∧ monopoly = o ∧ only = q then (1 : Int) else 0)]
  unfold markedSingleSourceLayerDataListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  have rearrange : (fun cover : CoverPredicate (Source core.val.val) =>
      if selectionSize (optionListing vertices).elements cover.val = d ∧
        selectionSize (optionListing vertices).elements (Sink core.val.val) = l ∧
        graphInDegree (optionListing vertices) core.val.val none = e ∧ decide (cover.val none) = s ∧
        graphMonopolyCount (optionListing vertices) core.val.val none = o ∧
        decide (SelectedOnlyMark cover.val) = q then (1 : Int) else 0) =
      (fun cover => if selectionSize (optionListing vertices).elements cover.val = d ∧
        decide (cover.val none) = s ∧ decide (SelectedOnlyMark cover.val) = q ∧
        (selectionSize (optionListing vertices).elements (Sink core.val.val) = l ∧
          graphInDegree (optionListing vertices) core.val.val none = e ∧
          graphMonopolyCount (optionListing vertices) core.val.val none = o) then (1 : Int) else 0) := by
    funext cover
    have same : (selectionSize (optionListing vertices).elements cover.val = d ∧
        selectionSize (optionListing vertices).elements (Sink core.val.val) = l ∧
        graphInDegree (optionListing vertices) core.val.val none = e ∧ decide (cover.val none) = s ∧
        graphMonopolyCount (optionListing vertices) core.val.val none = o ∧
        decide (SelectedOnlyMark cover.val) = q) ↔
      (selectionSize (optionListing vertices).elements cover.val = d ∧ decide (cover.val none) = s ∧
        decide (SelectedOnlyMark cover.val) = q ∧
        (selectionSize (optionListing vertices).elements (Sink core.val.val) = l ∧
          graphInDegree (optionListing vertices) core.val.val none = e ∧
          graphMonopolyCount (optionListing vertices) core.val.val none = o)) := by
      constructor
      · rintro ⟨hd, hl, he, hs, ho, hq⟩; exact ⟨hd, hs, hq, hl, he, ho⟩
      · rintro ⟨hd, hs, hq, hl, he, ho⟩; exact ⟨hd, hl, he, hs, ho, hq⟩
    simp only [same]
  change ((coverPredicateListing (optionListing vertices) (Source core.val.val)).elements.map _).sum = _
  rw [rearrange]
  exact marked_source_cover_weight_sum vertices core d s q _

end ReducibleFlow.Formal

