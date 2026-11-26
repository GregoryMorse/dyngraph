module
public import StandaloneValidHeaderFMMSharedHistories

@[expose] public section

/-! Literal _fmm_conefacT singleton and source-ordered two-bit additive updates.
The non-singleton SSD sink bound justifies the written m-t-1 exponent. -/
namespace ReducibleFlow.Formal

public theorem fmm_degree_unique_insert {K : Type} [DecidableEq K] (added : K × Int)
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup) :
    ((weightedTableInsert added table).map Prod.fst).Nodup := by
  induction table with
  | nil => simp [weightedTableInsert]
  | cons head tail ih =>
    have old := List.nodup_cons.mp unique
    by_cases same : head.1 = added.1
    · rw [weightedTableInsert, ite_eq_left same]; exact unique
    · rw [weightedTableInsert, ite_eq_right same]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨entry, inside, equal⟩ := List.mem_map.mp member
        have keys := weighted_table_insert_preserves_key_property added tail (fun key => key ≠ head.1)
          (Ne.symm same) (fun previous present different => old.1 (List.mem_map.mpr ⟨previous, present, different⟩))
        exact keys entry inside equal
      · exact ih old.2

public theorem fmm_degree_member_lookup {K : Type} [DecidableEq K]
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup) (entry : K × Int)
    (member : entry ∈ table) : table.lookup entry.1 = some entry.2 := by
  induction table with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same | later
    · subst entry
      rcases head with ⟨key, weight⟩
      exact List.lookup_cons_self
    · have old := List.nodup_cons.mp unique
      have different : entry.1 ≠ head.1 := fun equal => old.1 (List.mem_map.mpr ⟨entry, later, equal⟩)
      rcases head with ⟨key, weight⟩
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr different]
      exact ih old.2 later

theorem standalone_valid_header_fmm_ssd_nonsingleton_strict_bounds (m : Nat) (large : 1 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (entry : (Nat × Nat) × Int) (member : entry ∈ (standaloneValidHeaderFMMSSDQuery m state).1) :
    entry.1.1 < m ∧ entry.1.2 < m := by
  have query := standalone_valid_header_fmm_ssd_query_models m (by omega) state valid
  have positive := (query.1.2 entry member).1
  have written := fmm_degree_member_lookup _ query.1.1 entry member
  have native := standalone_valid_header_fmm_ssd_query_dictionary_native m (by omega) state valid entry.1.1 entry.1.2
  rw [written, Option.getD_some] at native
  obtain ⟨r, size⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  by_cases bounds : entry.1.1 < m ∧ entry.1.2 < m
  · exact bounds
  · have outside : r + 2 ≤ entry.1.1 ∨ r + 2 ≤ entry.1.2 := by omega
    rw [size, standalone_valid_header_fmm_ssd_native_outside r entry.1.1 entry.1.2 outside] at native
    omega

def standaloneValidHeaderFMMConeDegreeItem (m : Nat) (table : FiniteWeightedTable Nat)
    (entry : (Nat × Nat) × Int) : FiniteWeightedTable Nat :=
  let w := entry.2 * ((1 : Nat) <<< (m - entry.1.2 - 1) : Int)
  weightedTableInsert (entry.1.1 + 1, w) (weightedTableInsert (entry.1.1, w) table)

def standaloneValidHeaderFMMConeDegreeRows (m : Nat) (child : StandaloneEverywhereDAGTable)
    (table : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  child.foldl (standaloneValidHeaderFMMConeDegreeItem m) table

theorem standalone_valid_header_fmm_cone_degree_item_observation (m : Nat)
    (table : FiniteWeightedTable Nat) (entry : (Nat × Nat) × Int) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMConeDegreeItem m table entry) observe =
      weightedTableObservation table observe + entry.2 *
        (((1 : Nat) <<< (m - entry.1.2 - 1) : Int) * (observe entry.1.1 + observe (entry.1.1 + 1))) := by
  unfold standaloneValidHeaderFMMConeDegreeItem
  rw [weighted_table_insert_observation, weighted_table_insert_observation]
  simp only [Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem standalone_valid_header_fmm_cone_degree_rows_observation (m : Nat)
    (child : StandaloneEverywhereDAGTable) (table : FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMConeDegreeRows m child table) observe =
      weightedTableObservation table observe + weightedTableObservation child (fun key =>
        ((1 : Nat) <<< (m - key.2 - 1) : Int) * (observe key.1 + observe (key.1 + 1))) := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMConeDegreeRows, weightedTableObservation]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMConeDegreeRows m rest
      (standaloneValidHeaderFMMConeDegreeItem m table entry)) observe = _
    rw [ih, standalone_valid_header_fmm_cone_degree_item_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.add_assoc]

theorem standalone_valid_header_fmm_cone_degree_rows_unique (m : Nat)
    (child : StandaloneEverywhereDAGTable) (table : FiniteWeightedTable Nat)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMConeDegreeRows m child table).map Prod.fst).Nodup := by
  induction child generalizing table with
  | nil => exact unique
  | cons entry rest ih =>
    exact ih _ (fmm_degree_unique_insert _ _ (fmm_degree_unique_insert _ _ unique))

def standaloneValidHeaderFMMConeDegreeQuery (m : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  if m = 1 then ([(1, 1)], state) else
    let ssd := standaloneValidHeaderFMMSSDQuery m state
    (standaloneValidHeaderFMMConeDegreeRows m ssd.1 [], ssd.2)

theorem standalone_valid_header_fmm_cone_degree_query_models (m : Nat) (positive : 0 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMConeDegreeQuery m state).1 observe =
      (if m = 1 then observe 1 else IntPrefixSum (m + 1) (fun d => IntPrefixSum (m + 1) (fun t =>
        singleSourceSinkTable m d t * (2 ^ (m - t - 1) : Nat) * (observe d + observe (d + 1))))) ∧
    ((standaloneValidHeaderFMMConeDegreeQuery m state).1.map Prod.fst).Nodup ∧
      StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMConeDegreeQuery m state).2 := by
  by_cases one : m = 1
  · simp only [standaloneValidHeaderFMMConeDegreeQuery, ite_eq_left one,
      weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero]
    exact ⟨True.intro, by simp, valid⟩
  · have ssd := standalone_valid_header_fmm_ssd_query_models m positive state valid
    simp only [standaloneValidHeaderFMMConeDegreeQuery, ite_eq_right one]
    refine ⟨?_, standalone_valid_header_fmm_cone_degree_rows_unique m _ [] List.nodup_nil, ssd.2.2⟩
    rw [standalone_valid_header_fmm_cone_degree_rows_observation, ssd.2.1,
      standalone_valid_header_fmm_ssd_whole_native_observation m positive]
    simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add, Nat.one_shiftLeft, Int.mul_assoc]

theorem standalone_valid_header_fmm_cone_degree_query_native_lookup (m : Nat) (positive : 0 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (j : Nat) : weightedTableLookup (standaloneValidHeaderFMMConeDegreeQuery m state).1 j =
      flatMarkedConePortalNative m j := by
  unfold weightedTableLookup
  rw [(standalone_valid_header_fmm_cone_degree_query_models m positive state valid _).1]
  unfold flatMarkedConePortalNative
  by_cases one : m = 1
  · simp only [ite_eq_left one]
    by_cases hit : j = 1
    · subst j; rfl
    · rw [ite_eq_right (Ne.symm hit), ite_eq_right hit]
  · rw [ite_eq_right one, ite_eq_right one]
    apply int_prefix_sum_congr
    intro d _
    apply int_prefix_sum_congr
    intro t _
    simp only [Int.mul_assoc, Int.add_comm]

public theorem fmm_degree_dictionary_lookup (table : FiniteWeightedTable Nat)
    (unique : (table.map Prod.fst).Nodup) (key : Nat) :
    weightedTableLookup table key = (table.lookup key).getD 0 := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨headKey, weight⟩
    have keys := List.nodup_cons.mp unique
    have later := ih keys.2
    change weight * (if headKey = key then 1 else 0) + weightedTableLookup tail key = _
    by_cases same : key = headKey
    · have absent : weightedTableLookup tail key = 0 := by
        have zero := List.map_congr_left (l := tail) (f := fun entry =>
          entry.2 * (if entry.1 = key then (1 : Int) else 0)) (g := fun _ => (0 : Int))
          (fun entry member => by
            have different : entry.1 ≠ key := by
              intro equal
              exact keys.1 (List.mem_map.mpr ⟨entry, member, equal.trans same⟩)
            rw [ite_eq_right different, Int.mul_zero])
        exact (congrArg List.sum zero).trans (sum_map_zero_integer tail)
      rw [absent]
      simp only [same, ite_true, Int.mul_one, Int.add_zero,
        List.lookup_cons, beq_self_eq_true, Option.getD_some]
    · simp only [ite_eq_right (Ne.symm same), Int.mul_zero, Int.zero_add,
        List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact later

theorem standalone_valid_header_fmm_cone_degree_query_dictionary_native (m : Nat) (positive : 0 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (j : Nat) : ((standaloneValidHeaderFMMConeDegreeQuery m state).1.lookup j).getD 0 =
      flatMarkedConePortalNative m j := by
  rw [← fmm_degree_dictionary_lookup _
    (standalone_valid_header_fmm_cone_degree_query_models m positive state valid (fun _ => 0)).2.1]
  exact standalone_valid_header_fmm_cone_degree_query_native_lookup m positive state valid j

theorem standalone_valid_header_fmm_cone_degree_query_literal_count (n j : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (((standaloneValidHeaderFMMConeDegreeQuery (n + 1) state).1.lookup j).getD 0).toNat =
      flatMarkedConePortalDegreeCount (sumListing unitListing (finListing n)) (.inl ()) j := by
  rw [standalone_valid_header_fmm_cone_degree_query_dictionary_native (n + 1) (by omega) state valid j,
    ← flat_marked_cone_portal_all_positive_native_count n j, Int.toNat_natCast]

theorem standalone_valid_header_fmm_cone_degree_singleton (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMConeDegreeQuery 1 state = ([(1, 1)], state) := rfl

theorem standalone_valid_header_fmm_cone_degree_source_shift_safe (m : Nat) (large : 1 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (entry : (Nat × Nat) × Int) (member : entry ∈ (standaloneValidHeaderFMMSSDQuery m state).1) :
    (m : Int) - (entry.1.2 : Int) - 1 = ((m - entry.1.2 - 1 : Nat) : Int) := by
  have bound := (standalone_valid_header_fmm_ssd_nonsingleton_strict_bounds m large state valid entry member).2
  omega

end ReducibleFlow.Formal

