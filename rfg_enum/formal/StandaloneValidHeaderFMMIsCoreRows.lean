module
public import StandaloneValidHeaderFMMReturnCompletion
public import FiniteWeightedObservationExt

@[expose] public section

/-! Literal Is core-item writes and ordered FSP1 .items() traversal.
Zero additions are suppressed as in the actual add(q,w), while completion
cache calls still execute for every row, including a zero label multiplier. -/
namespace ReducibleFlow.Formal
universe u

public abbrev fmmIsCoreListingCarrier {A : Type u} (_ : FiniteListing A) : Type u := A

public theorem fmm_Is_core_unique_insert {K : Type} [DecidableEq K] (added : K × Int)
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

public theorem fmm_Is_core_dictionary_lookup (table : FiniteWeightedTable Nat)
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


def standaloneValidHeaderFMMIsCoreAdd (q : Nat) (weight : Int) (table : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat :=
  if weight = 0 then table else weightedTableInsert (q, weight) table

theorem standalone_valid_header_fmm_Is_core_add_observation (q : Nat) (weight : Int)
    (table : FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreAdd q weight table) observe =
      weightedTableObservation table observe + weight * observe q := by
  unfold standaloneValidHeaderFMMIsCoreAdd
  by_cases zero : weight = 0
  · rw [ite_eq_left zero, zero, Int.zero_mul, Int.add_zero]
  · rw [ite_eq_right zero, weighted_table_insert_observation]

def standaloneValidHeaderFMMIsCoreItemQuery (kg : List (Nat × Nat)) (c mult : Nat)
    (entry : (Nat × Nat) × Int) (table : FiniteWeightedTable Nat)
    (state : StandaloneValidHeaderFMMSSDState) : FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState :=
  let completed := standaloneValidHeaderFMMReturnCompletionQuery kg c entry.1.2 false state
  (standaloneValidHeaderFMMIsCoreAdd entry.1.1 ((mult : Int) * entry.2 * completed.1) table, completed.2)

theorem standalone_valid_header_fmm_Is_core_item_query_models
    (kg : List (Nat × Nat)) (c mult : Nat) (entry : (Nat × Nat) × Int)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).1 observe =
      weightedTableObservation table observe + (mult : Int) * entry.2 *
        standaloneValidHeaderFMMReturnCompletionSource kg c entry.1.2 false * observe entry.1.1 ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).2 := by
  have completed := standalone_valid_header_fmm_return_completion_query_models kg c entry.1.2 false state valid
  constructor
  · change weightedTableObservation (standaloneValidHeaderFMMIsCoreAdd entry.1.1
      ((mult : Int) * entry.2 * (standaloneValidHeaderFMMReturnCompletionQuery kg c entry.1.2 false state).1) table) observe = _
    rw [standalone_valid_header_fmm_Is_core_add_observation, completed.1]
  · exact completed.2

def standaloneValidHeaderFMMIsCoreRowsQuery (kg : List (Nat × Nat)) (c mult : Nat) :
    FiniteWeightedTable (Nat × Nat) → FiniteWeightedTable Nat → StandaloneValidHeaderFMMSSDState →
      FiniteWeightedTable Nat × StandaloneValidHeaderFMMSSDState
  | [], table, state => (table, state)
  | entry :: rest, table, state =>
    let next := standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state
    standaloneValidHeaderFMMIsCoreRowsQuery kg c mult rest next.1 next.2

theorem standalone_valid_header_fmm_Is_core_rows_query_models
    (kg : List (Nat × Nat)) (c mult : Nat) (entries : FiniteWeightedTable (Nat × Nat))
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult entries table state).1 observe =
      weightedTableObservation table observe + (mult : Int) * weightedTableObservation entries
        (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 false * observe key.1) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult entries table state).2 := by
  induction entries generalizing table state with
  | nil =>
    simp only [standaloneValidHeaderFMMIsCoreRowsQuery, weightedTableObservation, List.map_nil, List.sum_nil,
      Int.mul_zero, Int.add_zero]
    exact ⟨True.intro, valid⟩
  | cons entry rest ih =>
    have item := standalone_valid_header_fmm_Is_core_item_query_models kg c mult entry table state valid observe
    have tail := ih (standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).1
      (standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).2 item.2
    refine ⟨tail.1.trans ?_, tail.2⟩
    rw [item.1]
    simp only [weightedTableObservation, List.map_cons, List.sum_cons, Int.mul_add, Int.mul_assoc, Int.add_assoc]

theorem standalone_valid_header_fmm_FSP1_completed_WHOLE_core_code_observation
    {CacheOther V : Type} (kg : List (Nat × Nat)) (c : Nat) (vertices : FiniteListing V) (r : V)
    (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMReturnCoreQuery c cache).1
      (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 false * observe key.1) =
      ((flatMarkedReturnCoreCodeListing vertices r).elements.map (fun core =>
        standaloneValidHeaderFMMReturnCompletionSource kg c (flatMarkedReturnCoreCodeKey vertices r core).2 false *
          observe (flatMarkedReturnCoreCodeKey vertices r core).1)).sum := by
  have table := standalone_valid_header_fmm_return_core_query_original_dag_weight c vertices r size cache valid
    (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 false * observe key.1)
  have codes := flat_marked_return_core_code_weighted_count vertices r c size
    (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 false * observe key.1)
  exact table.trans codes.symm

theorem standalone_valid_header_fmm_Is_core_rows_ACTUAL_FSP1_whole_code_models
    {CacheOther V : Type} (kg : List (Nat × Nat)) (c mult : Nat) (vertices : FiniteListing V) (r : V)
    (size : vertices.elements.length = c - 1)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther) (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 observe =
      weightedTableObservation table observe + (mult : Int) *
        ((flatMarkedReturnCoreCodeListing vertices r).elements.map (fun core =>
          standaloneValidHeaderFMMReturnCompletionSource kg c (flatMarkedReturnCoreCodeKey vertices r core).2 false *
            observe (flatMarkedReturnCoreCodeKey vertices r core).1)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  have rows := standalone_valid_header_fmm_Is_core_rows_query_models kg c mult
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state valid observe
  rw [standalone_valid_header_fmm_FSP1_completed_WHOLE_core_code_observation kg c vertices r size cache cacheValid observe] at rows
  exact rows

public noncomputable def fmmIsPhysicalStrongCohortObservation
    (kg : List (Nat × Nat)) (c : Nat) {V : Type} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    {Other : Type} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (core : FlatMarkedReturnCoreCode Other r) (observe : Nat → Int) : Int :=
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  let population := flatMarkedCanonicalTerminalJointListing kg c vertices h allocation
    (flatMarkedCanonicalReturnSelectedFootprint kg c vertices h allocation labels r core (fun _ => False))
    interiors labels roots r core (fun _ => False)
  let strong := subtypeListing population (fun code =>
    Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val).val
      (fun v => v ≠ frame.physical (labels.forward (some r)))))
  (strong.elements.map (fun code => observe (graphInDegree vertices
    ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
      (frame.physical (labels.forward (some r)))))).sum

theorem standalone_valid_header_fmm_Is_core_rows_ACTUAL_FSP1_WHOLE_physical_cohorts
    {CacheOther V Other : Type} (kg : List (Nat × Nat)) (nonempty : kg ≠ [])
    (c mult : Nat) (positive : 0 < c) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 observe =
      weightedTableObservation table observe + (mult : Int) *
        ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
          fmmIsPhysicalStrongCohortObservation kg c vertices h allocation interiors labels roots r core observe)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
  have population := bijection_listing_length (optionListing interiors) frame.vertices
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [option_listing_size, flat_marked_actual_terminal_core_population kg c positive vertices h allocation (fun _ => False)] at population
  have size : interiors.elements.length = c - 1 := by omega
  have rows := standalone_valid_header_fmm_Is_core_rows_ACTUAL_FSP1_whole_code_models kg c mult interiors r size
    cache cacheValid table state valid observe
  have each : ∀ core : FlatMarkedReturnCoreCode Other r,
      standaloneValidHeaderFMMReturnCompletionSource kg c (flatMarkedReturnCoreCodeKey interiors r core).2 false *
        observe (flatMarkedReturnCoreCodeKey interiors r core).1 =
      fmmIsPhysicalStrongCohortObservation kg c vertices h allocation interiors labels roots r core observe := by
    intro core
    exact (Int.mul_comm _ _).trans (standalone_valid_header_fmm_return_completion_WHOLE_physical_FULL_q_observation
      kg nonempty c positive vertices h allocation interiors labels roots r core observe).symm
  have coefficients : ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
      standaloneValidHeaderFMMReturnCompletionSource kg c (flatMarkedReturnCoreCodeKey interiors r core).2 false *
        observe (flatMarkedReturnCoreCodeKey interiors r core).1)).sum =
      ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
        fmmIsPhysicalStrongCohortObservation kg c vertices h allocation interiors labels roots r core observe)).sum :=
    congrArg List.sum (List.map_congr_left (fun core _ => each core))
  rw [coefficients] at rows
  exact rows


theorem standalone_valid_header_fmm_Is_core_add_unique
    (q : Nat) (weight : Int) (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMIsCoreAdd q weight table).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMIsCoreAdd
  by_cases zero : weight = 0
  · rw [ite_eq_left zero]; exact unique
  · rw [ite_eq_right zero]; exact fmm_Is_core_unique_insert (q, weight) table unique

theorem standalone_valid_header_fmm_Is_core_item_query_unique
    (kg : List (Nat × Nat)) (c mult : Nat) (entry : (Nat × Nat) × Int)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup) (state : StandaloneValidHeaderFMMSSDState) :
    (((standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).1).map Prod.fst).Nodup :=
  standalone_valid_header_fmm_Is_core_add_unique _ _ table unique

theorem standalone_valid_header_fmm_Is_core_rows_query_unique
    (kg : List (Nat × Nat)) (c mult : Nat) (entries : FiniteWeightedTable (Nat × Nat))
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup) (state : StandaloneValidHeaderFMMSSDState) :
    (((standaloneValidHeaderFMMIsCoreRowsQuery kg c mult entries table state).1).map Prod.fst).Nodup := by
  induction entries generalizing table state with
  | nil => exact unique
  | cons entry rest ih =>
    exact ih (standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).1
      (standalone_valid_header_fmm_Is_core_item_query_unique kg c mult entry table unique state)
      (standaloneValidHeaderFMMIsCoreItemQuery kg c mult entry table state).2

theorem standalone_valid_header_fmm_Is_core_rows_ACTUAL_FSP1_dictionary_models
    {CacheOther V Other : Type} (kg : List (Nat × Nat)) (nonempty : kg ≠ [])
    (c mult : Nat) (positive : 0 < c) (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) (q : Nat) :
    (((standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1.lookup q).getD 0 =
      (table.lookup q).getD 0 + (mult : Int) *
        ((flatMarkedReturnCoreCodeListing interiors r).elements.map (fun core =>
          fmmIsPhysicalStrongCohortObservation kg c vertices h allocation interiors labels roots r core
            (fun key => if key = q then 1 else 0))).sum) ∧
    (((standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1).map Prod.fst).Nodup ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).2 := by
  have rows := standalone_valid_header_fmm_Is_core_rows_ACTUAL_FSP1_WHOLE_physical_cohorts kg nonempty c mult positive
    vertices h allocation interiors labels roots r cache cacheValid table state valid (fun key => if key = q then 1 else 0)
  have newUnique := standalone_valid_header_fmm_Is_core_rows_query_unique kg c mult
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table unique state
  have before := fmm_Is_core_dictionary_lookup table unique q
  have after := fmm_Is_core_dictionary_lookup
    (standaloneValidHeaderFMMIsCoreRowsQuery kg c mult (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table state).1 newUnique q
  have value := rows.1
  change weightedTableLookup _ q = weightedTableLookup table q + _ at value
  exact ⟨after.symm.trans (value.trans (congrArg (fun value => value + _) before)), newUnique, rows.2⟩


end ReducibleFlow.Formal

