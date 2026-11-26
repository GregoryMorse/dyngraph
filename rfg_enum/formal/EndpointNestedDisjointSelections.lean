module
public import EndpointInvariantRegionExtensions

@[expose] public section

/-! BOTH whole disjoint-region/nested-subset maps. The second physical
region is selected in the FULL complement of the first; no choice omitted. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure EndpointDisjointSelections (permutation : LabelIso V V) where
  first : InvariantPredicate permutation
  second : InvariantPredicate permutation
  disjoint : ∀ v, first.val v → ¬ second.val v

theorem endpoint_disjoint_selections_ext {permutation : LabelIso V V}
    (one two : EndpointDisjointSelections permutation) (firstSame : one.first = two.first) (secondSame : one.second = two.second) :
    one = two := by
  cases one
  cases two
  cases firstSame
  cases secondSame
  rfl

abbrev EndpointNestedDisjointSelections (permutation : LabelIso V V) :=
  (first : InvariantPredicate permutation) × InvariantPredicate (invariantSubsetPermutation permutation (complementInvariantPredicate permutation first))

def endpointDisjointSelectionsSplit {permutation : LabelIso V V} (data : EndpointDisjointSelections permutation) :
    EndpointNestedDisjointSelections permutation :=
  ⟨data.first, invariantPredicateRestriction permutation (complementInvariantPredicate permutation data.first) data.second⟩

def endpointDisjointSelectionsJoin {permutation : LabelIso V V} (data : EndpointNestedDisjointSelections permutation) :
    EndpointDisjointSelections permutation :=
  ⟨data.fst, endpointInvariantRegionExtend permutation (complementInvariantPredicate permutation data.fst) data.snd,
    fun v first second => endpoint_invariant_region_extension_supported permutation
      (complementInvariantPredicate permutation data.fst) data.snd v second first⟩

theorem endpoint_disjoint_selections_join_split {permutation : LabelIso V V} (data : EndpointDisjointSelections permutation) :
    endpointDisjointSelectionsJoin (endpointDisjointSelectionsSplit data) = data :=
  endpoint_disjoint_selections_ext _ _ rfl
    (endpoint_invariant_region_extend_restrict permutation (complementInvariantPredicate permutation data.first) data.second
      (fun v second first => data.disjoint v first second))

theorem endpoint_disjoint_selections_split_join {permutation : LabelIso V V} (data : EndpointNestedDisjointSelections permutation) :
    endpointDisjointSelectionsSplit (endpointDisjointSelectionsJoin data) = data := by
  rcases data with ⟨first, second⟩
  exact congrArg (Sigma.mk first)
    (endpoint_invariant_region_restrict_extend permutation (complementInvariantPredicate permutation first) second)

def endpointNestedDisjointLabels (permutation : LabelIso V V) :
    LabelIso (EndpointDisjointSelections permutation) (EndpointNestedDisjointSelections permutation) where
  forward := endpointDisjointSelectionsSplit
  backward := endpointDisjointSelectionsJoin
  left_inverse := endpoint_disjoint_selections_join_split
  right_inverse := endpoint_disjoint_selections_split_join

def endpointDisjointSelectionKeyLabels (permutation : LabelIso V V) :
    LabelIso (EndpointDisjointSelections permutation)
      {key : InvariantPredicate permutation × InvariantPredicate permutation // ∀ v, key.fst.val v → ¬ key.snd.val v} where
  forward data := ⟨(data.first, data.second), data.disjoint⟩
  backward key := ⟨key.val.fst, key.val.snd, key.property⟩
  left_inverse := by intro data; cases data; rfl
  right_inverse := by intro key; apply Subtype.ext; rfl

noncomputable def endpointDisjointSelectionsListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointDisjointSelections permutation) :=
  listingViaLabels (endpointDisjointSelectionKeyLabels permutation)
    (subtypeListing (productListing (invariantPredicateListing vertices permutation) (invariantPredicateListing vertices permutation)) _)

noncomputable def endpointNestedDisjointSelectionsListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EndpointNestedDisjointSelections permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun first =>
    invariantPredicateListing (subtypeListing vertices (fun v => ¬ first.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation first)))

theorem endpoint_disjoint_selections_entire_weighted_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EndpointNestedDisjointSelections permutation → Int) :
    ((endpointDisjointSelectionsListing vertices permutation).elements.map (fun data => weight (endpointDisjointSelectionsSplit data))).sum =
      ((endpointNestedDisjointSelectionsListing vertices permutation).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (endpointNestedDisjointLabels permutation) _ _ (fun _ => rfl)

end ReducibleFlow.Formal

