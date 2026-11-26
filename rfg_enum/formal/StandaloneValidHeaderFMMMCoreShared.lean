module
public import FlatMarkedMCoreOriginalGraphs
public import StandaloneValidHeaderFMMJointCache

@[expose] public section

/-! Actual cone-T FIRST, guarded FSP1core SECOND, signed rows THIRD, with
one shared d/s/m3 cache and complete original physical graph counts. -/
namespace ReducibleFlow.Formal
open Classical

public theorem coreSharedRowsValueIndependent (kg : List (Nat × Nat)) (c mult : Nat)
    (cone : FiniteWeightedTable Nat) (entries : FiniteWeightedTable (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (one two : StandaloneValidHeaderFMMSSDState)
    (oneValid : StandaloneValidHeaderFMMSSDCacheModels one) (twoValid : StandaloneValidHeaderFMMSSDCacheModels two)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone entries table one).1 observe =
      weightedTableObservation (standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone entries table two).1 observe := by
  exact (standalone_valid_header_fmm_M_core_rows_query_models kg c mult cone entries table one oneValid observe).1.trans
    (standalone_valid_header_fmm_M_core_rows_query_models kg c mult cone entries table two twoValid observe).1.symm

def standaloneValidHeaderFMMMCoreSharedShapeQuery {Other : Type} (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) (standaloneValidHeaderFMMSharedProject cache)
  let prepared := standaloneValidHeaderFMMCacheAssemble
    (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
  if 2≤c then
    let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    let rows := standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c
      ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2)
    (rows.1,standaloneValidHeaderFMMCacheAssemble
      (rows.2.dag.map (fun entry => (entry.1.2,entry.2))) rows.2.ssd (standaloneValidHeaderFMMCacheForeign cores.2))
  else (table,prepared)

theorem standalone_valid_header_fmm_M_core_shared_shape_WHOLE_original_joint_models
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache).1
      (fun key => if key.2.2=t then observe key.1 else 0) =
        weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+
          ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
            (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=t)).elements.map
              (fun graph => observe (graphInDegree vertices graph.val.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache).2 := by
  let state := standaloneValidHeaderFMMSharedProject cache
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
  let prepared := standaloneValidHeaderFMMCacheAssemble
    (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
  have conedValid := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid.1.1 (fun _ => 0)).2.2
  have preparedValid := standalone_valid_header_fmm_SSD_assemble_joint_models coned.2 conedValid cache valid
  by_cases core : 2≤c
  · let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    have coresValid : StandaloneValidHeaderFMMJointCacheModels cores.2 :=
      standalone_valid_header_fmm_shared_m3_joint_models (c-1) prepared preparedValid
    let mult := (flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0
    have rowsValid := (standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2) coresValid.1.1 (fun _ => 0)).2
    have physical := standalone_valid_header_fmm_M_core_rows_WHOLE_original_profile_graph_models
      k g rest c t core vertices h x r hx hr xr shape prepared preparedValid.2 table state valid.1.1 observe
    have moved := coreSharedRowsValueIndependent ((k,g)::rest) c mult coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2) coned.2 coresValid.1.1 conedValid
      (fun key => if key.2.2=t then observe key.1 else 0)
    refine ⟨?_,?_⟩
    · simpa only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_left core] using moved.trans physical.1
    · simpa only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_left core] using
        standalone_valid_header_fmm_SSD_assemble_joint_models _ rowsValid cores.2 coresValid
  · have physical := standalone_valid_header_fmm_M_core_guarded_shape_WHOLE_original_models
      k g rest c t vertices h x r hx hr xr shape prepared preparedValid.2 table state valid.1.1 observe
    simp only [standaloneValidHeaderFMMMCoreShapeQuery,ite_eq_right core] at physical
    simpa only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_right core] using ⟨physical.1,preparedValid⟩

public theorem coreSharedAssembleForeign {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable)) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (key : String × Nat) (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") :
    (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)).lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append, List.lookup_append, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup, standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD, ite_eq_right notS,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim notD notS), Option.none_or]

public theorem coreSharedM3Foreign {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notM : key.1 ≠ "m3") :
    (standaloneValidHeaderFMMSharedM3Query n cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  change (standaloneValidHeaderFMMMarkedAssemble _ _ (standaloneValidHeaderFMMMarkedForeign cache)).lookup (tag,n) = _
  unfold standaloneValidHeaderFMMMarkedAssemble
  rw [List.lookup_append, List.lookup_append, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_marked_encode_lookup, standalone_valid_header_fmm_marked_foreign_lookup]
  simp only [ite_eq_right notD, ite_eq_right notM,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "m3") from fun hit => hit.elim notD notM), Option.none_or]


theorem standalone_valid_header_fmm_M_core_shared_shape_unique {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    (((standaloneValidHeaderFMMMCoreSharedShapeQuery n k g rest c table cache).1).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMMCoreSharedShapeQuery
  split
  · exact standalone_valid_header_fmm_M_core_rows_query_unique _ _ _ _ _ table unique _
  · exact unique

theorem standalone_valid_header_fmm_M_core_shared_shape_foreign_lookup {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") (notM : key.1≠"m3") :
    (standaloneValidHeaderFMMMCoreSharedShapeQuery n k g rest c table cache).2.lookup key=cache.lookup key := by
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) (standaloneValidHeaderFMMSharedProject cache)
  let prepared := standaloneValidHeaderFMMCacheAssemble
    (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
  have before : prepared.lookup key=cache.lookup key := coreSharedAssembleForeign _ _ cache key notD notS
  by_cases core : 2≤c
  · let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    have marked : cores.2.lookup key=prepared.lookup key := coreSharedM3Foreign (c-1) prepared key notD notM
    have after := coreSharedAssembleForeign
      ((standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c
        ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1 cores.1 table
        (standaloneValidHeaderFMMSharedProject cores.2)).2.dag.map (fun entry => (entry.1.2,entry.2)))
      (standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c
        ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1 cores.1 table
        (standaloneValidHeaderFMMSharedProject cores.2)).2.ssd cores.2 key notD notS
    simpa only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_left core] using after.trans (marked.trans before)
  · simpa only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_right core] using before

end ReducibleFlow.Formal


