module
public import MarkedSourceCutChoices

@[expose] public section

/-! The actual local signed SCC population loses EXACTLY the one marked
root component orbit. Every other source orbit is retained in the sieve. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem marked_selection_remove_root (listing : FiniteListing V) (root : V) (selected : V → Prop)
    (rootSelected : selected root) :
    selectionSize listing.elements selected =
      selectionSize (subtypeListing listing (fun vertex => vertex ≠ root)).elements
        (fun vertex => selected vertex.val) + 1 := by
  classical
  let others := subtypeListing listing (fun vertex => vertex ≠ root)
  have values : others.elements.map Subtype.val = listing.elements.erase root := by
    change (uniqueList (subtypeVertices (fun vertex => vertex ≠ root) listing.elements)).map Subtype.val = _
    rw [uniqueList_eq_of_nodup (subtypeVertices_nodup _ listing.nodup), subtypeVertices_values,
      listing.nodup.erase_eq_filter root]
    apply List.filter_congr
    intro vertex _
    apply Bool.eq_iff_iff.mpr
    simp
  have erasedCount : selectionSize others.elements (fun vertex => selected vertex.val) =
      selectionSize (listing.elements.erase root) selected := by
    unfold selectionSize
    have filtered : (others.elements.map Subtype.val).filter (fun vertex => decide (selected vertex)) =
        (others.elements.filter (fun vertex => decide (selected vertex.val))).map Subtype.val := List.filter_map
    rw [values] at filtered
    have counted := congrArg List.length filtered
    rw [List.length_map] at counted
    exact counted.symm
  have reordered := (List.perm_cons_erase (listing.complete root)).filter (fun vertex => decide (selected vertex))
  have counted := reordered.length_eq
  rw [List.filter_cons_of_pos (by exact decide_eq_true rootSelected), List.length_cons] at counted
  change selectionSize listing.elements selected = selectionSize others.elements (fun vertex => selected vertex.val) + 1
  exact counted.trans (congrArg (fun size => size + 1) erasedCount.symm)

noncomputable def markedSccSourceCutSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V)
    (cut : MarkedSccSourceCut permutation E root) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices cut.val.val.val)
    (invariantSubsetPermutation permutation cut.val.val) (inducedRelation E cut.val.val.val)
      (sccSourceInducedInvariant invariant cut.val.val) - 1)

theorem marked_source_internal_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V)
    (cut : MarkedSccSourceCut permutation E root) :
    sccSourceGraphOrbitCount (subtypeListing vertices cut.val.val.val)
      (invariantSubsetPermutation permutation cut.val.val) (inducedRelation E cut.val.val.val)
        (sccSourceInducedInvariant invariant cut.val.val) =
      selectionSize (otherSccSourceOrbitListing vertices permutation E invariant root).elements
        (markedSccSourceCutToChoices invariant cut).val + 1 := by
  rw [← scc_source_cut_internal_orbit_count vertices permutation E invariant cut.val]
  exact marked_selection_remove_root (sccSourceOrbitListing vertices permutation E invariant)
    (sccSourceVertexOrbit permutation E invariant root) (sccSourceCutToChoices invariant cut.val).val cut.property

theorem marked_source_cut_actual_sign_choices (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V)
    (cut : MarkedSccSourceCut permutation E root) :
    markedSccSourceCutSign vertices permutation E invariant root cut =
      AlternatingSign (selectionSize (otherSccSourceOrbitListing vertices permutation E invariant root).elements
        (markedSccSourceCutToChoices invariant cut).val) := by
  rw [markedSccSourceCutSign, marked_source_internal_orbit_count, Nat.add_sub_cancel]

theorem marked_source_whole_signed_choices (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V) :
    ((markedSccSourceCutListing vertices permutation E root).elements.map
      (markedSccSourceCutSign vertices permutation E invariant root)).sum =
      ((markedSccSourceChoicesListing vertices permutation E invariant root).elements.map (fun chosen =>
        AlternatingSign (selectionSize (otherSccSourceOrbitListing vertices permutation E invariant root).elements chosen.val))).sum := by
  rw [marked_scc_source_whole_weighted_choices vertices permutation E invariant root]
  apply congrArg List.sum
  apply List.map_congr_left
  intro chosen _
  rw [marked_source_cut_actual_sign_choices, marked_scc_source_cut_choices_roundtrip]

theorem marked_source_choices_whole_guarded_sieve (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (root : V) :
    ((markedSccSourceChoicesListing vertices permutation E invariant root).elements.map (fun chosen =>
      AlternatingSign (selectionSize (otherSccSourceOrbitListing vertices permutation E invariant root).elements chosen.val))).sum =
      @ite Int (Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))
        (sccSourceVertexOrbit permutation E invariant root)) (Classical.propDecidable _)
        (ContainedSieve (otherSccSourceOrbitListing vertices permutation E invariant root).elements
          (fun orbit => Source (PermutationOrbitRelation (Condensation E)
            (sccSourceComponentPermutation permutation E invariant)) orbit.val)) 0 := by
  classical
  let others := otherSccSourceOrbitListing vertices permutation E invariant root
  let source := Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))
  have evaluated := weighted_subtype_sum_integer (predicateListing others.elements others.complete)
    (fun chosen : OtherSccSourceOrbit permutation E invariant root → Prop =>
      source (sccSourceVertexOrbit permutation E invariant root) ∧ ∀ orbit, chosen orbit → source orbit.val)
    (fun chosen => AlternatingSign (selectionSize others.elements chosen))
  refine evaluated.trans ?_
  have complete : (predicateListing others.elements others.complete).elements = predicateCandidates others.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup others.nodup)
  rw [complete]
  by_cases rootSource : source (sccSourceVertexOrbit permutation E invariant root)
  · rw [ite_eq_left rootSource]
    unfold ContainedSieve
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have allowed : (source (sccSourceVertexOrbit permutation E invariant root) ∧ ∀ orbit, selected orbit → source orbit.val) ↔
        SelectionHit others.elements (fun orbit => source orbit.val) selected :=
      ⟨fun hit orbit _ chosen => hit.2 orbit chosen,
        fun hit => ⟨rootSource, fun orbit chosen => hit orbit (others.complete orbit) chosen⟩⟩
    by_cases hit : SelectionHit others.elements (fun orbit => source orbit.val) selected
    · rw [ite_eq_left (allowed.mpr hit), ite_eq_left hit]
    · rw [ite_eq_right (fun valid => hit (allowed.mp valid)), ite_eq_right hit]
  · rw [ite_eq_right rootSource]
    have zero : (predicateCandidates others.elements).map (fun selected =>
        if source (sccSourceVertexOrbit permutation E invariant root) ∧ ∀ orbit, selected orbit → source orbit.val then
          AlternatingSign (selectionSize others.elements selected) else 0) =
        (predicateCandidates others.elements).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left
      intro selected _
      rw [ite_eq_right (fun valid => rootSource valid.1)]
    exact (congrArg List.sum zero).trans (sum_map_zero_integer _)

end ReducibleFlow.Formal

