module
public import SccSourceOrbitSelections
public import WeightedSelectionSieve

@[expose] public section

/-! Actual source-SCC cut cancellation, with one sign for each selected
SCC permutation ORBIT. The carrier and its source predicate come from
the literal graph; finiteness and the nonempty source event are derived. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def sccSourceCutOrbitSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E)
    (cut : SccSourceInvariantCut permutation E) : Int :=
  AlternatingSign (selectionSize (sccSourceOrbitListing vertices permutation E invariant).elements
    (sccSourceCutToChoices invariant cut).val)

theorem scc_source_choice_sign_sieve (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    ((sccSourceOrbitChoicesListing vertices permutation E invariant).elements.map (fun chosen =>
      AlternatingSign (selectionSize (sccSourceOrbitListing vertices permutation E invariant).elements chosen.val))).sum =
      ContainedSieve (sccSourceOrbitListing vertices permutation E invariant).elements
        (Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))) := by
  classical
  let orbits := sccSourceOrbitListing vertices permutation E invariant
  have evaluated := weighted_subtype_sum_integer (predicateListing orbits.elements orbits.complete)
    (fun chosen : SccSourceOrbit permutation E invariant → Prop => ∀ orbit, chosen orbit → Source
      (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant)) orbit)
    (fun chosen => AlternatingSign (selectionSize orbits.elements chosen))
  refine evaluated.trans ?_
  have complete : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  rw [complete]
  unfold ContainedSieve
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have allowed : (∀ orbit, selected orbit → Source
        (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant)) orbit) ↔
      SelectionHit orbits.elements
        (Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))) selected :=
    ⟨fun hit orbit _ chosen => hit orbit chosen, fun hit orbit chosen => hit orbit (orbits.complete orbit) chosen⟩
  rw [propext allowed]

theorem scc_source_cut_whole_sign_sieve (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    ((sccSourceInvariantCutListing vertices permutation E).elements.map
      (sccSourceCutOrbitSign vertices permutation E invariant)).sum =
      ContainedSieve (sccSourceOrbitListing vertices permutation E invariant).elements
        (Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))) := by
  rw [scc_source_cut_whole_weighted_choices vertices permutation E invariant]
  have same : ((sccSourceOrbitChoicesListing vertices permutation E invariant).elements.map (fun chosen =>
      sccSourceCutOrbitSign vertices permutation E invariant (sccSourceChoicesToCut invariant chosen))) =
      (sccSourceOrbitChoicesListing vertices permutation E invariant).elements.map (fun chosen =>
        AlternatingSign (selectionSize (sccSourceOrbitListing vertices permutation E invariant).elements chosen.val)) := by
    apply List.map_congr_left
    intro chosen _
    unfold sccSourceCutOrbitSign
    rw [scc_source_cut_choices_roundtrip]
  rw [same]
  exact scc_source_choice_sign_sieve vertices permutation E invariant

theorem scc_source_orbit_exists (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (nonempty : Nonempty V) :
    SomeHit (sccSourceOrbitListing vertices permutation E invariant).elements
      (Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))) := by
  have componentsNonempty : Nonempty (Component E) := nonempty.elim (fun v => ⟨componentOf E v⟩)
  obtain ⟨component, source⟩ := finite_acyclic_has_source (quotientListing vertices (sccSetoid E))
    (condensation_acyclic E) componentsNonempty
  refine ⟨permutationOrbitOf (sccSourceComponentPermutation permutation E invariant) component,
    (sccSourceOrbitListing vertices permutation E invariant).complete _, ?_⟩
  exact (permutation_orbit_source_iff (scc_source_condensation_invariant permutation E invariant) component).mpr source

theorem scc_source_cut_nonempty_cancellation (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) (nonempty : Nonempty V) :
    ((sccSourceInvariantCutListing vertices permutation E).elements.map
      (sccSourceCutOrbitSign vertices permutation E invariant)).sum = 0 := by
  classical
  rw [scc_source_cut_whole_sign_sieve, signed_contained_sieve
    (sccSourceOrbitListing vertices permutation E invariant).nodup, ite_eq_left
      (scc_source_orbit_exists vertices permutation E invariant nonempty)]

theorem scc_source_cut_whole_unit (vertices : FiniteListing V) (permutation : LabelIso V V)
    (E : V → V → Prop) (invariant : PermutationInvariant permutation E) :
    ((sccSourceInvariantCutListing vertices permutation E).elements.map
      (sccSourceCutOrbitSign vertices permutation E invariant)).sum =
      if vertices.elements.length = 0 then 1 else 0 := by
  classical
  by_cases nonempty : Nonempty V
  · have positive := finite_listing_positive vertices (Classical.choice nonempty)
    rw [scc_source_cut_nonempty_cancellation vertices permutation E invariant nonempty,
      ite_eq_right (by omega)]
  · have noOrbit : ∀ orbit : SccSourceOrbit permutation E invariant, False := by
      intro orbit
      induction orbit using Quotient.inductionOn with
      | h component => induction component using Quotient.inductionOn with | h v => exact nonempty ⟨v⟩
    have noEvent : ¬ SomeHit (sccSourceOrbitListing vertices permutation E invariant).elements
        (Source (PermutationOrbitRelation (Condensation E) (sccSourceComponentPermutation permutation E invariant))) :=
      fun ⟨orbit, _, _⟩ => noOrbit orbit
    have zero : vertices.elements.length = 0 := by
      cases vertices.elements with
      | nil => rfl
      | cons v _ => exact False.elim (nonempty ⟨v⟩)
    rw [scc_source_cut_whole_sign_sieve, signed_contained_sieve
      (sccSourceOrbitListing vertices permutation E invariant).nodup, ite_eq_right noEvent, ite_eq_left zero]

end ReducibleFlow.Formal

