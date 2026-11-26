module
public import StandaloneValidHeaderFMMSkipConeNative
public import FiniteWeightedObservationExt

@[expose] public section

/-! Actual _fmm_A: ordered shapes, labels/core/skip-shell/conefacT calls and
additive item writes. Every coefficient counts the WHOLE original marked
full-degree graph family; dictionary uniqueness/support adapter is separate. -/
namespace ReducibleFlow.Formal

public theorem fmm_A_unique_insert {K : Type} [DecidableEq K] (added : K × Int)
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

public theorem fmm_A_dictionary_lookup (table : FiniteWeightedTable Nat)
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


def standaloneValidHeaderFMMAMerge (base : Nat) (child table : FiniteWeightedTable Nat) : FiniteWeightedTable Nat :=
  child.foldl (fun current entry => weightedTableInsert (entry.1, (base : Int) * entry.2) current) table

theorem standalone_valid_header_fmm_A_merge_observation (base : Nat)
    (child table : FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMAMerge base child table) observe =
      weightedTableObservation table observe + (base : Int) * weightedTableObservation child observe := by
  induction child generalizing table with
  | nil => simp [standaloneValidHeaderFMMAMerge, weightedTableObservation]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMAMerge base rest
      (weightedTableInsert (entry.1, (base : Int) * entry.2) table)) observe = _
    rw [ih, weighted_table_insert_observation]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.mul_add, Int.mul_assoc, Int.add_assoc]

def standaloneValidHeaderFMMARowQuery (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  match shape.1 with
  | [] => (table, state)
  | (k, _g) :: _rest =>
      let labels := (flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2)).getD 0
      let core := standaloneEverywhereFlatStrongQuery shape.2 state.dag
      let shells := standaloneValidHeaderFMMShellQuery shape.1 shape.2 0 true ⟨core.2, state.ssd⟩
      let base := labels * core.1.toNat * shells.1
      let cone := standaloneValidHeaderFMMConeDegreeQuery (1 + k) shells.2
      (standaloneValidHeaderFMMAMerge base cone.1 table, cone.2)

noncomputable def standaloneValidHeaderFMMAWeight (n : Nat) (shape : List (Nat × Nat) × Nat) (j : Nat) : Nat :=
  match shape.1 with
  | [] => 0
  | (k, g) :: rest => numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2) *
      flatMarkedRecursiveFirstDegreeNative k g rest shape.2 j

theorem standalone_valid_header_fmm_A_row_query_models (n : Nat) (shape : List (Nat × Nat) × Nat)
    (legal : FlatMarkedLiteralShape n shape.1 shape.2) (table : FiniteWeightedTable Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) (j : Nat) :
    weightedTableLookup (standaloneValidHeaderFMMARowQuery n shape table state).1 j =
      weightedTableLookup table j + (standaloneValidHeaderFMMAWeight n shape j : Int) ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMARowQuery n shape table state).2 := by
  rcases shape with ⟨kg, c⟩
  cases kg with
  | nil => exact False.elim (legal.1 rfl)
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    have core := standalone_everywhere_flat_strong_query_models c legal.2.1 state.dag valid.1
    have coreState : StandaloneValidHeaderFMMSSDCacheModels
        ⟨(standaloneEverywhereFlatStrongQuery c state.dag).2, state.ssd⟩ := ⟨core.2, valid.2⟩
    have shell := standalone_valid_header_fmm_shell_query_models ((k, g) :: rest) c 0 true _ coreState
    have cone := standalone_valid_header_fmm_cone_degree_query_models (1 + k) (by omega)
      (standaloneValidHeaderFMMShellQuery ((k, g) :: rest) c 0 true
        ⟨(standaloneEverywhereFlatStrongQuery c state.dag).2, state.ssd⟩).2 shell.2 (fun _ => 0)
    have labels : flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups ((k, g) :: rest) c) =
        some (numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups ((k, g) :: rest) c)) := by
      unfold flatMarkedLabelsNative
      rw [flat_marked_labels_loop_exact _ _ _ (flat_marked_label_groups_budget _ _ _ legal), Nat.one_mul]
    unfold standaloneValidHeaderFMMARowQuery
    dsimp only
    constructor
    · unfold weightedTableLookup
      rw [standalone_valid_header_fmm_A_merge_observation]
      change weightedTableLookup table j + _ * weightedTableLookup _ j = _
      rw [standalone_valid_header_fmm_cone_degree_query_native_lookup _ (by omega) _ shell.2 j,
        labels, core.1, Int.toNat_natCast, shell.1]
      simp only [Option.getD_some]
      have nonnegative : 0 ≤ flatMarkedConePortalNative (1 + k) j := by
        have count := flat_marked_cone_portal_all_positive_native_count k j
        have size : k + 1 = 1 + k := Nat.add_comm _ _
        rw [size] at count
        rw [← count]
        exact Int.natCast_nonneg _
      have cast := Int.toNat_of_nonneg nonnegative
      rw [← cast, ← Int.natCast_mul]
      congr 1
      apply congrArg (fun value : Nat => (value : Int))
      simp only [standaloneValidHeaderFMMAWeight]
      have equality := congrArg
        (fun value => numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups ((k, g) :: rest) c) * value)
        (standalone_valid_header_fmm_skip_first_degree_native k g c j rest)
      simpa only [Nat.mul_assoc] using equality
    · exact cone.2.2

def standaloneValidHeaderFMMARowsQuery (n : Nat) : List (List (Nat × Nat) × Nat) →
    FiniteWeightedTable Nat → StandaloneValidHeaderFMMSSDState →
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState
  | [], table, state => (table, state)
  | shape :: rest, table, state =>
      let row := standaloneValidHeaderFMMARowQuery n shape table state
      standaloneValidHeaderFMMARowsQuery n rest row.1 row.2

theorem standalone_valid_header_fmm_A_rows_query_models (n : Nat) (shapes : List (List (Nat × Nat) × Nat))
    (legal : ∀ shape ∈ shapes, FlatMarkedLiteralShape n shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (j : Nat) :
    weightedTableLookup (standaloneValidHeaderFMMARowsQuery n shapes table state).1 j =
      weightedTableLookup table j + ((shapes.map (fun shape => (standaloneValidHeaderFMMAWeight n shape j : Int))).sum) ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMARowsQuery n shapes table state).2 := by
  induction shapes generalizing table state with
  | nil => exact ⟨by simp [standaloneValidHeaderFMMARowsQuery], valid⟩
  | cons shape rest ih =>
    have row := standalone_valid_header_fmm_A_row_query_models n shape (legal shape List.mem_cons_self) table state valid j
    have later := ih (fun item member => legal item (List.mem_cons.mpr (Or.inr member)))
      (standaloneValidHeaderFMMARowQuery n shape table state).1
      (standaloneValidHeaderFMMARowQuery n shape table state).2 row.2
    constructor
    · change weightedTableLookup (standaloneValidHeaderFMMARowsQuery n rest
        (standaloneValidHeaderFMMARowQuery n shape table state).1
        (standaloneValidHeaderFMMARowQuery n shape table state).2).1 j = _
      rw [later.1, row.1]
      simp only [List.map_cons, List.sum_cons, Int.add_assoc]
    · exact later.2

def standaloneValidHeaderFMMAQuery (s : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMARowsQuery (s + 2) (flatMarkedShapes (s + 2)) [] state

theorem standalone_valid_header_fmm_A_query_native (s j : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    weightedTableLookup (standaloneValidHeaderFMMAQuery s state).1 j = (flatMarkedWholeDegreeShapeNative (s + 2) j : Int) ∧
      StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMAQuery s state).2 := by
  have rows := standalone_valid_header_fmm_A_rows_query_models (s + 2) (flatMarkedShapes (s + 2))
    (fun shape member => (flat_marked_shapes_mem_iff _ _ _).mp member) [] state valid j
  constructor
  · change weightedTableLookup (standaloneValidHeaderFMMARowsQuery (s + 2) (flatMarkedShapes (s + 2)) [] state).1 j = _
    rw [rows.1, sum_map_nat_cast]
    change 0 + _ = _
    simp only [Int.zero_add, standaloneValidHeaderFMMAWeight, flatMarkedWholeDegreeShapeNative]
    rfl
  · exact rows.2

theorem standalone_valid_header_fmm_A_query_WHOLE_original_count {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (s j : Nat)
    (size : vertices.elements.length = s + 2) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (weightedTableLookup (standaloneValidHeaderFMMAQuery s state).1 j).toNat =
      finiteCardinality ⟨flatMarkedWholeDegreeValidGraphListing vertices h x j⟩ := by
  rw [(standalone_valid_header_fmm_A_query_native s j state valid).1, Int.toNat_natCast,
    flat_marked_WHOLE_original_degree_native_shape_sum vertices different j, size]

theorem standalone_valid_header_fmm_A_merge_unique (base : Nat) (child table : FiniteWeightedTable Nat)
    (unique : (table.map Prod.fst).Nodup) : ((standaloneValidHeaderFMMAMerge base child table).map Prod.fst).Nodup := by
  induction child generalizing table with
  | nil => exact unique
  | cons entry rest ih => exact ih _ (fmm_A_unique_insert _ _ unique)

theorem standalone_valid_header_fmm_A_row_query_unique (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (state : StandaloneValidHeaderFMMSSDState) :
    ((standaloneValidHeaderFMMARowQuery n shape table state).1.map Prod.fst).Nodup := by
  rcases shape with ⟨kg, c⟩
  cases kg with
  | nil => exact unique
  | cons pair rest => exact standalone_valid_header_fmm_A_merge_unique _ _ table unique

theorem standalone_valid_header_fmm_A_rows_query_unique (n : Nat) (shapes : List (List (Nat × Nat) × Nat))
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (state : StandaloneValidHeaderFMMSSDState) :
    ((standaloneValidHeaderFMMARowsQuery n shapes table state).1.map Prod.fst).Nodup := by
  induction shapes generalizing table state with
  | nil => exact unique
  | cons shape rest ih =>
    exact ih _ (standalone_valid_header_fmm_A_row_query_unique n shape table unique state) _

theorem standalone_valid_header_fmm_A_query_dictionary_native (s j : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    ((standaloneValidHeaderFMMAQuery s state).1.lookup j).getD 0 = (flatMarkedWholeDegreeShapeNative (s + 2) j : Int) := by
  have unique : ((standaloneValidHeaderFMMAQuery s state).1.map Prod.fst).Nodup :=
    standalone_valid_header_fmm_A_rows_query_unique (s + 2) (flatMarkedShapes (s + 2)) [] List.nodup_nil state
  exact (fmm_A_dictionary_lookup (standaloneValidHeaderFMMAQuery s state).1 unique j).symm.trans
    (standalone_valid_header_fmm_A_query_native s j state valid).1

theorem standalone_valid_header_fmm_A_dictionary_WHOLE_original_count {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (s j : Nat)
    (size : vertices.elements.length = s + 2) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (((standaloneValidHeaderFMMAQuery s state).1.lookup j).getD 0).toNat =
      finiteCardinality ⟨flatMarkedWholeDegreeValidGraphListing vertices h x j⟩ := by
  rw [standalone_valid_header_fmm_A_query_dictionary_native s j state valid, Int.toNat_natCast,
    flat_marked_WHOLE_original_degree_native_shape_sum vertices different j, size]

noncomputable def flatMarkedWholeOriginalDegreeHistogram {V : Type u} (vertices : FiniteListing V)
    (h x : V) : FiniteWeightedTable Nat :=
  (flatMarkedWholeValidGraphListing vertices h x).elements.map (fun graph =>
    (selectionSize vertices.elements (fun v => graph.val.val x v), (1 : Int)))

theorem standalone_valid_header_fmm_A_query_WHOLE_original_items {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (s : Nat)
    (size : vertices.elements.length = s + 2) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMAQuery s state).1 observe =
      weightedTableObservation (flatMarkedWholeOriginalDegreeHistogram vertices h x) observe := by
  apply weighted_table_lookup_observation_ext
  intro j
  rw [(standalone_valid_header_fmm_A_query_native s j state valid).1]
  unfold flatMarkedWholeOriginalDegreeHistogram weightedTableLookup weightedTableObservation
  rw [List.map_map]
  simp only [Function.comp_def, Int.one_mul]
  rw [finite_listing_indicator_count_integer]
  have graphs := flat_marked_WHOLE_original_degree_native_shape_sum vertices different j
  rw [size] at graphs
  exact congrArg (fun n : Nat => (n : Int)) graphs.symm

end ReducibleFlow.Formal

