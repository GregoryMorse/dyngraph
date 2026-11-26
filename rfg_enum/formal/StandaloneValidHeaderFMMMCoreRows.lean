module
public import FlatMarkedFirstDegreeCohortPartition
public import StandaloneValidHeaderFMMMSingleRows

@[expose] public section

/-! Literal _fmm_M core branch: each FSP1 row runs the signed skipcone0
completion before traversing the already queried cone-T table. -/
namespace ReducibleFlow.Formal
open Classical

public theorem coreMAddObservation (key : StandaloneValidHeaderFMMP2bMKey) (weight : Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMAdd key weight table) observe =
      weightedTableObservation table observe + weight * observe key := by
  unfold standaloneValidHeaderFMMMAdd
  by_cases zero : weight=0
  · rw [ite_eq_left zero,zero,Int.zero_mul,Int.add_zero]
  · rw [ite_eq_right zero,weighted_table_insert_observation]

public theorem coreMAddUnique (key : StandaloneValidHeaderFMMP2bMKey) (weight : Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMMAdd key weight table).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMMAdd
  split
  · exact unique
  · have added := standalone_cfg_dictionary_write_unique (key,standaloneCfgDictionaryRead table key+weight) table unique
    rw [standalone_cfg_dictionary_assignment_as_increment] at added
    exact added

def standaloneValidHeaderFMMMCoreDegreeRows (q : Nat) (weight : Int) :
    FiniteWeightedTable Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey
  | [], table => table
  | entry::rest, table => standaloneValidHeaderFMMMCoreDegreeRows q weight rest
      (standaloneValidHeaderFMMMAdd (q,0,entry.1) (weight*entry.2) table)

theorem standalone_valid_header_fmm_M_core_degree_rows_observation (q : Nat) (weight : Int)
    (entries : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreDegreeRows q weight entries table) observe =
      weightedTableObservation table observe + weight * weightedTableObservation entries (fun t => observe (q,0,t)) := by
  induction entries generalizing table with
  | nil => simp only [standaloneValidHeaderFMMMCoreDegreeRows,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons entry rest ih =>
    rw [standaloneValidHeaderFMMMCoreDegreeRows,ih,coreMAddObservation]
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem standalone_valid_header_fmm_M_core_degree_rows_unique (q : Nat) (weight : Int)
    (entries : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMMCoreDegreeRows q weight entries table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons entry rest ih => exact ih _ (coreMAddUnique _ _ table unique)

def standaloneValidHeaderFMMMCoreItemQuery (kg : List (Nat × Nat)) (c mult : Nat)
    (cone : FiniteWeightedTable Nat) (entry : (Nat × Nat) × Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSSDState :=
  let completed := standaloneValidHeaderFMMReturnCompletionQuery kg c entry.1.2 true state
  (standaloneValidHeaderFMMMCoreDegreeRows entry.1.1 ((mult:Int)*entry.2*completed.1) cone table,completed.2)

theorem standalone_valid_header_fmm_M_core_item_query_models (kg : List (Nat × Nat)) (c mult : Nat)
    (cone : FiniteWeightedTable Nat) (entry : (Nat × Nat) × Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreItemQuery kg c mult cone entry table state).1 observe =
      weightedTableObservation table observe + (mult:Int)*entry.2*
        standaloneValidHeaderFMMReturnCompletionSource kg c entry.1.2 true *
          weightedTableObservation cone (fun t => observe (entry.1.1,0,t)) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMMCoreItemQuery kg c mult cone entry table state).2 := by
  have completed := standalone_valid_header_fmm_return_completion_query_models kg c entry.1.2 true state valid
  constructor
  · change weightedTableObservation (standaloneValidHeaderFMMMCoreDegreeRows entry.1.1
      ((mult:Int)*entry.2*(standaloneValidHeaderFMMReturnCompletionQuery kg c entry.1.2 true state).1) cone table) observe = _
    rw [standalone_valid_header_fmm_M_core_degree_rows_observation,completed.1]
  · exact completed.2

def standaloneValidHeaderFMMMCoreRowsQuery (kg : List (Nat × Nat)) (c mult : Nat) (cone : FiniteWeightedTable Nat) :
    FiniteWeightedTable (Nat × Nat) → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      StandaloneValidHeaderFMMSSDState →
        FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSSDState
  | [], table, state => (table,state)
  | entry::rest, table, state =>
    let next := standaloneValidHeaderFMMMCoreItemQuery kg c mult cone entry table state
    standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone rest next.1 next.2

theorem standalone_valid_header_fmm_M_core_rows_query_models (kg : List (Nat × Nat)) (c mult : Nat)
    (cone : FiniteWeightedTable Nat) (entries : FiniteWeightedTable (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone entries table state).1 observe =
      weightedTableObservation table observe + (mult:Int)*weightedTableObservation entries
        (fun key => standaloneValidHeaderFMMReturnCompletionSource kg c key.2 true *
          weightedTableObservation cone (fun t => observe (key.1,0,t))) ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone entries table state).2 := by
  induction entries generalizing table state with
  | nil =>
    simp only [standaloneValidHeaderFMMMCoreRowsQuery,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
    exact ⟨True.intro,valid⟩
  | cons entry rest ih =>
    have item := standalone_valid_header_fmm_M_core_item_query_models kg c mult cone entry table state valid observe
    have tail := ih (standaloneValidHeaderFMMMCoreItemQuery kg c mult cone entry table state).1
      (standaloneValidHeaderFMMMCoreItemQuery kg c mult cone entry table state).2 item.2
    refine ⟨tail.1.trans ?_,tail.2⟩
    rw [item.1]
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem standalone_valid_header_fmm_M_core_rows_query_unique (kg : List (Nat × Nat)) (c mult : Nat)
    (cone : FiniteWeightedTable Nat) (entries : FiniteWeightedTable (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (state : StandaloneValidHeaderFMMSSDState) :
    (((standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone entries table state).1).map Prod.fst).Nodup := by
  induction entries generalizing table state with
  | nil => exact unique
  | cons entry rest ih =>
    exact ih _ (standalone_valid_header_fmm_M_core_degree_rows_unique _ _ cone table unique) _

public theorem coreMDegreeObservation (entries : FiniteWeightedTable Nat) (q t : Nat) (observe : Nat → Int) :
    weightedTableObservation entries (fun j => if j=t then observe q else 0) =
      observe q * weightedTableLookup entries t := by
  unfold weightedTableObservation weightedTableLookup
  have each : (fun entry : Nat × Int => entry.2*(if entry.1=t then observe q else 0)) =
      (fun entry => observe q*(entry.2*(if entry.1=t then 1 else 0))) := by
    funext entry
    by_cases same : entry.1=t <;> simp [same,Int.mul_comm]
  rw [each,sum_map_mul_left_integer]
  rfl

theorem standalone_valid_header_fmm_M_core_rows_FIRST_degree_WHOLE_literal_models
    (k g : Nat) (rest : List (Nat × Nat)) (c t mult : Nat) (positive : 0 < c)
    {CacheOther V : Type} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache) (observe : Nat → Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let kg := (k,g)::rest
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let degree := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code =>
      selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
    let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
    let queried := standaloneValidHeaderFMMMCoreRowsQuery kg c mult coned.1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2
    weightedTableObservation queried.1 (fun key => if key.2.2=t then observe key.1 else 0) =
      weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0) +
        (mult:Int)*
      ((subtypeListing (flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r)
        (fun code => degree code.val=t)).elements.map (fun code =>
          observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
            (frame.physical (labels.forward (some r)))) )).sum ∧ StandaloneValidHeaderFMMSSDCacheModels queried.2 := by
  have cone := standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)
  have rows := standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult
    (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table
    (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).2 cone.2.2
    (fun key => if key.2.2=t then observe key.1 else 0)
  have native := standalone_valid_header_fmm_cone_degree_query_native_lookup (1+k) (by omega) state valid t
  have coneCount := flat_marked_cone_portal_all_positive_native_count k t
  have nonnegative : 0 ≤ flatMarkedConePortalNative (1+k) t := by
    rw [Nat.add_comm] at coneCount
    rw [← coneCount]
    exact Int.natCast_nonneg _
  have cast : ((flatMarkedConePortalNative (1+k) t).toNat:Int) = flatMarkedConePortalNative (1+k) t :=
    Int.toNat_of_nonneg nonnegative
  have weights : (fun key : Nat × Nat => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
      weightedTableObservation (standaloneValidHeaderFMMConeDegreeQuery (1+k) state).1
        (fun j => if j=t then observe key.1 else 0)) =
      (fun key => observe key.1 * standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
        (flatMarkedConePortalNative (1+k) t).toNat) := by
    funext key
    rw [coreMDegreeObservation,native,cast]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [weights] at rows
  have physical := standalone_valid_header_fmm_FSP1_FIRST_degree_WHOLE_literal_return_count
    k g rest c t positive vertices h allocation interiors labels roots r cache cacheValid (fun q _ => observe q)
  rw [physical] at rows
  exact rows

end ReducibleFlow.Formal

