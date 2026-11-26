module
public import EndpointPointingProductLaws

@[expose] public section

/-! BOTH complete three-region grouping maps. Left grouping selects the
union of first/second and then first inside it; all physical regions kept. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def endpointInvariantRegionUnion (permutation : LabelIso V V) (first second : InvariantPredicate permutation) :
    InvariantPredicate permutation :=
  ⟨fun v => first.val v ∨ second.val v, fun v => or_congr (first.property v) (second.property v)⟩

abbrev EndpointContainedSelections (permutation : LabelIso V V) :=
  (carrier : InvariantPredicate permutation) × InvariantPredicate (invariantSubsetPermutation permutation carrier)

def endpointContainedSelectionsSplit {permutation : LabelIso V V} (data : EndpointDisjointSelections permutation) :
    EndpointContainedSelections permutation :=
  ⟨endpointInvariantRegionUnion permutation data.first data.second,
    invariantPredicateRestriction permutation (endpointInvariantRegionUnion permutation data.first data.second) data.first⟩

def endpointContainedSelectionsJoin {permutation : LabelIso V V} (data : EndpointContainedSelections permutation) :
    EndpointDisjointSelections permutation :=
  ⟨endpointInvariantRegionExtend permutation data.fst data.snd,
    endpointInvariantRegionExtend permutation data.fst
      (complementInvariantPredicate (invariantSubsetPermutation permutation data.fst) data.snd), by
    intro v first second
    obtain ⟨one, sameOne, yes⟩ := first
    obtain ⟨two, sameTwo, no⟩ := second
    have same : one = two := Subtype.ext (sameOne.trans sameTwo.symm)
    exact no (same ▸ yes)⟩

theorem endpoint_contained_selections_join_split {permutation : LabelIso V V} (data : EndpointDisjointSelections permutation) :
    endpointContainedSelectionsJoin (endpointContainedSelectionsSplit data) = data := by
  apply endpoint_disjoint_selections_ext
  · exact endpoint_invariant_region_extend_restrict permutation _ data.first (fun _ member => Or.inl member)
  · apply Subtype.ext
    funext v
    apply propext
    constructor
    · rintro ⟨point, same, noFirst⟩
      cases same
      rcases point.property with yesFirst | yesSecond
      · exact False.elim (noFirst yesFirst)
      · exact yesSecond
    · intro member
      exact ⟨⟨v, Or.inr member⟩, rfl, fun first => data.disjoint v first member⟩

theorem endpoint_contained_selection_ext (first second : EndpointContainedSelections permutation)
    (carrierSame : first.fst = second.fst)
    (selectedSame : endpointInvariantRegionExtend permutation first.fst first.snd =
      endpointInvariantRegionExtend permutation second.fst second.snd) : first = second := by
  rcases first with ⟨carrier, inside⟩
  rcases second with ⟨other, otherInside⟩
  cases carrierSame
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  funext v
  apply propext
  exact (endpoint_invariant_region_extension_member_iff permutation carrier inside v).symm.trans
    ((Iff.of_eq (congrArg (fun selected : InvariantPredicate permutation => selected.val v.val) selectedSame)).trans
      (endpoint_invariant_region_extension_member_iff permutation carrier otherInside v))

theorem endpoint_contained_selections_split_join {permutation : LabelIso V V} (data : EndpointContainedSelections permutation) :
    endpointContainedSelectionsSplit (endpointContainedSelectionsJoin data) = data := by
  apply endpoint_contained_selection_ext
  · apply Subtype.ext
    funext v
    apply propext
    constructor
    · intro member
      rcases member with first | second
      · exact endpoint_invariant_region_extension_supported permutation data.fst data.snd v first
      · exact endpoint_invariant_region_extension_supported permutation data.fst
          (complementInvariantPredicate (invariantSubsetPermutation permutation data.fst) data.snd) v second
    · intro member
      classical
      by_cases inside : data.snd.val ⟨v, member⟩
      · exact Or.inl ⟨⟨v, member⟩, rfl, inside⟩
      · exact Or.inr ⟨⟨v, member⟩, rfl, inside⟩
  · exact endpoint_invariant_region_extend_restrict permutation _ _ (fun _ member => Or.inl member)

def endpointContainedSelectionLabels (permutation : LabelIso V V) :
    LabelIso (EndpointDisjointSelections permutation) (EndpointContainedSelections permutation) where
  forward := endpointContainedSelectionsSplit
  backward := endpointContainedSelectionsJoin
  left_inverse := endpoint_contained_selections_join_split
  right_inverse := endpoint_contained_selections_split_join

noncomputable def endpointContainedSelectionsListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointContainedSelections permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun carrier =>
    invariantPredicateListing (subtypeListing vertices carrier.val) (invariantSubsetPermutation permutation carrier))

theorem endpoint_contained_selections_entire_weighted_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EndpointContainedSelections permutation → Int) :
    ((endpointDisjointSelectionsListing vertices permutation).elements.map (fun data => weight (endpointContainedSelectionsSplit data))).sum =
      ((endpointContainedSelectionsListing vertices permutation).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (endpointContainedSelectionLabels permutation) _ _ (fun _ => rfl)

end ReducibleFlow.Formal

