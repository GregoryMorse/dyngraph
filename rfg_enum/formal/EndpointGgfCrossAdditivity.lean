module
public import EndpointProfileUnitLaws

@[expose] public section

/-! Exact full GGF cross-factor additivity on the SAME actual three-region
populations. Profile words and all gcd orbit pairs are retained. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem endpoint_cross_left_word_permutation (first second right : List Nat) (same : first.Perm second) :
    unrestrictedCycleCross first right = unrestrictedCycleCross second right :=
  permutation_sum_nat (same.map (fun a => (right.map (fun b => Nat.gcd a b)).sum))

theorem endpoint_cross_left_word_append (first second right : List Nat) :
    unrestrictedCycleCross (first ++ second) right = unrestrictedCycleCross first right + unrestrictedCycleCross second right := by
  unfold unrestrictedCycleCross
  rw [List.map_append, List.sum_append]

theorem endpoint_cross_profile_sum_left (first second right : NumericCycleProfile) :
    unrestrictedCycleCross (unrestrictedCycleProfileWord (numericCycleProfileSum first second)) (unrestrictedCycleProfileWord right) =
      unrestrictedCycleCross (unrestrictedCycleProfileWord first) (unrestrictedCycleProfileWord right) +
        unrestrictedCycleCross (unrestrictedCycleProfileWord second) (unrestrictedCycleProfileWord right) := by
  rw [← ggf_source_sorted_profile_column]
  exact (endpoint_cross_left_word_permutation _ _ _ (sorted_mass_list_permutation _)).trans
    (endpoint_cross_left_word_append _ _ _)

theorem endpoint_cross_profile_sum_right (left first second : NumericCycleProfile) :
    unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord (numericCycleProfileSum first second)) =
      unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord first) +
        unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord second) := by
  rw [ggf_source_cross_comm, endpoint_cross_profile_sum_left,
    ggf_source_cross_comm (unrestrictedCycleProfileWord first), ggf_source_cross_comm (unrestrictedCycleProfileWord second)]

theorem endpoint_actual_region_profile_sum_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    (actualPermutationNumericProfile vertices permutation).multiplicity =
      (numericCycleProfileSum (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected)).multiplicity :=
  funext (invariant_selection_cycle_inventory_split vertices permutation selected)

theorem endpoint_disjoint_union_profile_sum_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    (actualMarkedNumericProfile vertices permutation (endpointInvariantRegionUnion permutation data.first data.second)).multiplicity =
      (numericCycleProfileSum (actualMarkedNumericProfile vertices permutation data.first)
        (actualMarkedNumericProfile vertices permutation data.second)).multiplicity := by
  have split := endpoint_actual_region_profile_sum_inventory
    (subtypeListing vertices (endpointContainedSelectionsSplit data).fst.val)
    (invariantSubsetPermutation permutation (endpointContainedSelectionsSplit data).fst) (endpointContainedSelectionsSplit data).snd
  have first := endpoint_contained_first_profile_inventory vertices permutation data
  have second := endpoint_contained_second_profile_inventory vertices permutation data
  refine split.trans ?_
  funext length
  change _ + _ = _ + _
  exact (congrArg (fun n => n + _) (congrFun first length)).trans
    (congrArg (fun n => (actualMarkedNumericProfile vertices permutation data.first).multiplicity length + n) (congrFun second length))

theorem endpoint_disjoint_remainder_profile_sum_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    (actualUnmarkedNumericProfile vertices permutation data.first).multiplicity =
      (numericCycleProfileSum (actualMarkedNumericProfile vertices permutation data.second)
        (actualUnmarkedNumericProfile vertices permutation (endpointInvariantRegionUnion permutation data.first data.second))).multiplicity := by
  have split := endpoint_actual_region_profile_sum_inventory (subtypeListing vertices (fun v => ¬ data.first.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first)) (endpointDisjointSelectionsSplit data).snd
  have second := endpoint_nested_second_profile_inventory vertices permutation data
  have last := endpoint_nested_last_profile_inventory vertices permutation data
  refine split.trans ?_
  funext length
  change _ + _ = _ + _
  exact (congrArg (fun n => n + _) (congrFun second length)).trans
    (congrArg (fun n => (actualMarkedNumericProfile vertices permutation data.second).multiplicity length + n) (congrFun last length))

theorem endpoint_three_profile_cross_power_associativity (first second third : NumericCycleProfile) :
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord first) (unrestrictedCycleProfileWord second) : Nat) *
      2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (numericCycleProfileSum first second)) (unrestrictedCycleProfileWord third) =
      2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord second) (unrestrictedCycleProfileWord third) *
        2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord first) (unrestrictedCycleProfileWord (numericCycleProfileSum second third)) := by
  rw [endpoint_cross_profile_sum_left, endpoint_cross_profile_sum_right, ← Nat.pow_add, ← Nat.pow_add]
  apply congrArg (fun n => 2 ^ n)
  omega

end ReducibleFlow.Formal

