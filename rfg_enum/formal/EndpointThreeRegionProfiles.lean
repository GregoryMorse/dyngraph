module
public import EndpointContainedSelectionCoordinates

@[expose] public section

/-! Literal three-region profile transport for BOTH association schedules.
Actual nested vertices/permutations are bijective to their physical regions. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def endpointExtendedRegionLabels (permutation : LabelIso V V) (carrier : InvariantPredicate permutation)
    (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) :
    LabelIso {point : {v // carrier.val v} // selected.val point}
      {v // (endpointInvariantRegionExtend permutation carrier selected).val v} where
  forward point := ⟨point.val.val, ⟨point.val, rfl, point.property⟩⟩
  backward point :=
    let inside : {v // carrier.val v} := ⟨point.val, endpoint_invariant_region_extension_supported permutation carrier selected point.val point.property⟩
    ⟨inside, (endpoint_invariant_region_extension_member_iff permutation carrier selected inside).mp point.property⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

theorem endpoint_extended_region_permutation_commutes (permutation : LabelIso V V) (carrier : InvariantPredicate permutation)
    (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) (point : {point : {v // carrier.val v} // selected.val point}) :
    (endpointExtendedRegionLabels permutation carrier selected).forward
      ((invariantSubsetPermutation (invariantSubsetPermutation permutation carrier) selected).forward point) =
      (invariantSubsetPermutation permutation (endpointInvariantRegionExtend permutation carrier selected)).forward
        ((endpointExtendedRegionLabels permutation carrier selected).forward point) := Subtype.ext rfl

theorem endpoint_extended_region_actual_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (carrier : InvariantPredicate permutation) (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) :
    (actualMarkedNumericProfile (subtypeListing vertices carrier.val) (invariantSubsetPermutation permutation carrier) selected).multiplicity =
      (actualMarkedNumericProfile vertices permutation (endpointInvariantRegionExtend permutation carrier selected)).multiplicity :=
  permutation_orbit_inventory_relabel _ _ (endpointExtendedRegionLabels permutation carrier selected) _ _
    (endpoint_extended_region_permutation_commutes permutation carrier selected)

theorem endpoint_contained_first_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    (actualMarkedNumericProfile (subtypeListing vertices (endpointContainedSelectionsSplit data).fst.val)
      (invariantSubsetPermutation permutation (endpointContainedSelectionsSplit data).fst) (endpointContainedSelectionsSplit data).snd).multiplicity =
      (actualMarkedNumericProfile vertices permutation data.first).multiplicity := by
  have original := endpoint_extended_region_actual_profile_inventory vertices permutation
    (endpointContainedSelectionsSplit data).fst (endpointContainedSelectionsSplit data).snd
  have same := congrArg EndpointDisjointSelections.first (endpoint_contained_selections_join_split data)
  exact original.trans (congrArg (fun selected => (actualMarkedNumericProfile vertices permutation selected).multiplicity) same)

theorem endpoint_contained_second_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    (actualUnmarkedNumericProfile (subtypeListing vertices (endpointContainedSelectionsSplit data).fst.val)
      (invariantSubsetPermutation permutation (endpointContainedSelectionsSplit data).fst) (endpointContainedSelectionsSplit data).snd).multiplicity =
      (actualMarkedNumericProfile vertices permutation data.second).multiplicity := by
  have original := endpoint_extended_region_actual_profile_inventory vertices permutation
    (endpointContainedSelectionsSplit data).fst
    (complementInvariantPredicate (invariantSubsetPermutation permutation (endpointContainedSelectionsSplit data).fst)
      (endpointContainedSelectionsSplit data).snd)
  have same := congrArg EndpointDisjointSelections.second (endpoint_contained_selections_join_split data)
  exact original.trans (congrArg (fun selected => (actualMarkedNumericProfile vertices permutation selected).multiplicity) same)

theorem endpoint_nested_second_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    (actualMarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.first.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first))
        (endpointDisjointSelectionsSplit data).snd).multiplicity =
      (actualMarkedNumericProfile vertices permutation data.second).multiplicity :=
  endpoint_nested_complement_inventory vertices permutation data.first data.second data.disjoint

theorem endpoint_nested_last_physical_region (permutation : LabelIso V V) (data : EndpointDisjointSelections permutation) :
    endpointInvariantRegionExtend permutation (complementInvariantPredicate permutation data.first)
      (complementInvariantPredicate (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first))
        (endpointDisjointSelectionsSplit data).snd) =
      complementInvariantPredicate permutation (endpointInvariantRegionUnion permutation data.first data.second) := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro ⟨point, same, notSecond⟩ union
    cases same
    rcases union with first | second
    · exact point.property first
    · exact notSecond second
  · intro outside
    exact ⟨⟨v, fun first => outside (Or.inl first)⟩, rfl, fun second => outside (Or.inr second)⟩

theorem endpoint_nested_last_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.first.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first))
        (endpointDisjointSelectionsSplit data).snd).multiplicity =
      (actualUnmarkedNumericProfile vertices permutation (endpointInvariantRegionUnion permutation data.first data.second)).multiplicity := by
  have original := endpoint_extended_region_actual_profile_inventory vertices permutation (complementInvariantPredicate permutation data.first)
    (complementInvariantPredicate (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first))
      (endpointDisjointSelectionsSplit data).snd)
  rw [endpoint_nested_last_physical_region] at original
  exact original

end ReducibleFlow.Formal

