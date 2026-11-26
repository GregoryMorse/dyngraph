module
public import StandaloneValidHeaderFMMMLastQueries
public import StandaloneValidHeaderFMMMCoreRows

@[expose] public section

/-! Literal multi-shell M P2 outer loop and precomputed first-T inner loop.
The existing zero-suppressed (q,0,t) row operator is reused directly. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMMLastRows (mult w : Nat) (cone : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey
  | [], table => table
  | entry::rest, table => standaloneValidHeaderFMMMLastRows mult w cone rest
      (standaloneValidHeaderFMMMCoreDegreeRows entry.1 ((mult:Int)*(w:Int)*entry.2) cone table)

theorem standalone_valid_header_fmm_M_last_rows_observation (mult w : Nat) (cone entries : FiniteWeightedTable Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMLastRows mult w cone entries table) observe =
      weightedTableObservation table observe + (mult:Int)*(w:Int)*weightedTableObservation entries
        (fun q => weightedTableObservation cone (fun t => observe (q,0,t))) := by
  induction entries generalizing table with
  | nil => simp only [standaloneValidHeaderFMMMLastRows,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons entry rest ih =>
    rw [standaloneValidHeaderFMMMLastRows,ih,standalone_valid_header_fmm_M_core_degree_rows_observation]
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem standalone_valid_header_fmm_M_last_rows_unique (mult w : Nat) (cone entries : FiniteWeightedTable Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMMLastRows mult w cone entries table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons entry rest ih => exact ih _ (standalone_valid_header_fmm_M_core_degree_rows_unique _ _ cone table unique)

def standaloneValidHeaderFMMMLastRowsQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize mult : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let prepared := standaloneValidHeaderFMMMLastPreparedQuery kg c lastConeSize cache
  (standaloneValidHeaderFMMMLastRows mult prepared.1 cone prepared.2.1 table,prepared.2.2)

theorem standalone_valid_header_fmm_M_last_rows_query_native_models {Other : Type}
    (kg : List (Nat × Nat)) (c lastConeSize mult : Nat) (lastPositive : 0<lastConeSize)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMLastRowsQuery kg c lastConeSize mult cone table cache).1 observe =
      weightedTableObservation table observe + (mult:Int)*(standaloneValidHeaderFMMMLastSource kg c:Int)*
        weightedTableObservation (standaloneValidHeaderFMMP2Query lastConeSize cache).1
          (fun q => weightedTableObservation cone (fun t => observe (q,0,t))) ∧
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMLastRowsQuery kg c lastConeSize mult cone table cache).2 := by
  have loop := standalone_valid_header_fmm_shared_M_last_loop_joint_sm3_models kg c cache valid
  have initial := standalone_valid_header_fmm_P2_actual_sm3_query_native_observation lastConeSize lastPositive cache valid
    (fun q => weightedTableObservation cone (fun t => observe (q,0,t)))
  have after := standalone_valid_header_fmm_P2_actual_sm3_query_native_observation lastConeSize lastPositive
    (standaloneValidHeaderFMMSharedMLastLoopQuery kg c cache).2 loop.2
    (fun q => weightedTableObservation cone (fun t => observe (q,0,t)))
  refine ⟨?_,after.2⟩
  change weightedTableObservation (standaloneValidHeaderFMMMLastRows mult _ cone _ table) observe = _
  rw [standalone_valid_header_fmm_M_last_rows_observation]
  simp only [standaloneValidHeaderFMMMLastPreparedQuery]
  rw [loop.1,after.1,← initial.1]

theorem standalone_valid_header_fmm_M_last_rows_WHOLE_physical_FIRST_degree_models
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat) (positive : 0 < c) (interior : 1 ≤ k)
    {V Other : Type} (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (((a,b)::rest) ++ [(k,g)]) c))
    (tagged : allocation.tag r = some (3 * ((a,b)::rest).length + 1))
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state) :
    weightedTableObservation (standaloneValidHeaderFMMMLastRowsQuery ((a,b)::(rest++[(k,g)])) c (1+k) (FlatStrongNumber c)
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).1
      (fun key => if key.2.2=t then observe key.1 else 0) =
        weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+
          ((flatMarkedRecursiveCodeListing (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).elements.map (fun code =>
      if selectionSize vertices.elements (fun v =>
          ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val
            (flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).mark v)=t then
        if (∀ dest, ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val r dest → dest = h) ∧
          Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val
            (fun v => v ≠ r)) then
        observe (graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest) ++ [(k,g)]) c vertices h allocation).assemble code).val r)
        else 0
      else 0)).sum ∧ StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMLastRowsQuery ((a,b)::(rest++[(k,g)])) c (1+k) (FlatStrongNumber c)
        (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).2 := by
  let cone := (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1
  have rows := standalone_valid_header_fmm_M_last_rows_query_native_models ((a,b)::(rest++[(k,g)])) c (1+k)
    (FlatStrongNumber c) (by omega) cone table cache valid (fun key => if key.2.2=t then observe key.1 else 0)
  have lookup := standalone_valid_header_fmm_cone_degree_query_native_lookup (1+a) (by omega) state stateValid t
  have each : (fun q => weightedTableObservation cone (fun j => if j=t then observe q else 0)) =
      (fun q => observe q * flatMarkedConePortalNative (1+a) t) := by
    funext q
    unfold weightedTableObservation
    have weights : (fun entry : Nat × Int => entry.2*(if entry.1=t then observe q else 0)) =
        (fun entry => observe q*(entry.2*(if entry.1=t then 1 else 0))) := by
      funext entry
      by_cases same : entry.1=t <;> simp [same,Int.mul_comm]
    rw [weights,sum_map_mul_left_integer]
    change observe q*weightedTableLookup cone t=_
    rw [lookup]
  have product : weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1
      (fun q => observe q*flatMarkedConePortalNative (1+a) t) =
      weightedTableObservation (standaloneValidHeaderFMMP2Query (1+k) cache).1 observe * flatMarkedConePortalNative (1+a) t := by
    unfold weightedTableObservation
    simp only [← Int.mul_assoc]
    exact sum_map_mul_right_integer _ _ _
  rw [each,product] at rows
  have coneCount := flat_marked_cone_portal_all_positive_native_count a t
  have nonnegative : 0≤flatMarkedConePortalNative (1+a) t := by
    rw [Nat.add_comm] at coneCount
    rw [← coneCount]
    exact Int.natCast_nonneg _
  have cast : ((flatMarkedConePortalNative (1+a) t).toNat:Int)=flatMarkedConePortalNative (1+a) t :=
    Int.toNat_of_nonneg nonnegative
  have count := standalone_valid_header_fmm_M_last_skip_BOTH_loop_WHOLE_recursive_graph_count
    a b rest k g c t positive interior vertices h r allocation tagged cache valid observe
  rw [Int.natCast_mul,Int.natCast_mul,cast] at count
  refine ⟨rows.1.trans ?_,rows.2⟩
  rw [count]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

end ReducibleFlow.Formal

