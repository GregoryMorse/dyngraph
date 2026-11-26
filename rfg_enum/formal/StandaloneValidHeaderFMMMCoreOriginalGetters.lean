module
public import StandaloneValidHeaderFMMMCoreSharedSupport

@[expose] public section

/-! Exact actual shared core get(default0) for the WHOLE original physical graph population. -/
namespace ReducibleFlow.Formal
open Classical

theorem standalone_valid_header_fmm_M_core_shared_shape_g0_WHOLE_original_lookup
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c t : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache)
    (q : Nat) :
    weightedTableLookup (standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache).1 (q,0,t) =
        weightedTableLookup table (q,0,t)+
          ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
            (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=t)).elements.map
              (fun graph => (if graphInDegree vertices graph.val.val.val.val r=q then (1:Int) else 0))).sum ∧
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache).2 := by
  have actual := standalone_valid_header_fmm_M_core_shared_shape_WHOLE_original_joint_models
    vertices h x r hx hr xr k g rest c t shape table cache valid (fun n => if n=q then 1 else 0)
  refine ⟨?_,actual.2⟩
  by_cases core : 2≤c
  · let state := standaloneValidHeaderFMMSharedProject cache
    let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
    let prepared := standaloneValidHeaderFMMCacheAssemble
      (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
    let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    have coneValid := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid.1.1 (fun _ => 0)).2.2
    have preparedValid := standalone_valid_header_fmm_SSD_assemble_joint_models coned.2 coneValid cache valid
    have coresValid : StandaloneValidHeaderFMMJointCacheModels cores.2 :=
      standalone_valid_header_fmm_shared_m3_joint_models (c-1) prepared preparedValid
    let mult := (flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0
    have full := (standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2) coresValid.1.1
      (fun key => if key=(q,0,t) then 1 else 0)).1
    have slice := (standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2) coresValid.1.1
      (fun key => if key.2.2=t then (if key.1=q then 1 else 0) else 0)).1
    have same : (fun key : Nat × Nat => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
        weightedTableObservation coned.1 (fun j => if (key.1,0,j)=(q,0,t) then 1 else 0)) =
        (fun key => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
          weightedTableObservation coned.1 (fun j => if j=t then (if key.1=q then 1 else 0) else 0)) := by
      funext key
      congr 1
      apply congrArg (weightedTableObservation coned.1)
      funext j
      by_cases first : key.1=q <;> by_cases second : j=t <;> simp [Prod.mk.injEq,first,second]
    rw [same] at full
    have values := actual.1
    simp only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_left core] at values ⊢
    rw [slice] at values
    have coefficient := Int.add_left_cancel values
    rw [coefficient] at full
    exact full
  · have values := actual.1
    simp only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_right core] at values ⊢
    have zero := Int.add_left_cancel ((Int.add_zero _).trans values)
    rw [← zero,Int.add_zero]

public theorem coreOriginalDefaultRead (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (key : StandaloneValidHeaderFMMP2bMKey) : standaloneCfgDictionaryRead table key = (table.lookup key).getD 0 := by
  induction table with
  | nil => rfl
  | cons entry tail ih =>
    rcases entry with ⟨other,weight⟩
    by_cases same : other=key
    · subst other; simp [standaloneCfgDictionaryRead]
    · simp only [standaloneCfgDictionaryRead,ite_eq_right same,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact ih

theorem standalone_valid_header_fmm_M_core_shared_shape_ALL_triple_WHOLE_original_default0_getters
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache).1.lookup key).getD 0 =
        (table.lookup key).getD 0+
          (if key.2.1=0 then ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
            (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=key.2.2)).elements.map
              (fun graph => (if graphInDegree vertices graph.val.val.val.val r=key.1 then (1:Int) else 0))).sum else 0) ∧
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache).2 := by
  let queried := standaloneValidHeaderFMMMCoreSharedShapeQuery vertices.elements.length k g rest c table cache
  have newUnique := standalone_valid_header_fmm_M_core_shared_shape_unique vertices.elements.length k g rest c table unique cache
  have before := standalone_cfg_dictionary_read_whole_lookup table unique key
  have after := standalone_cfg_dictionary_read_whole_lookup queried.1 newUnique key
  rw [coreOriginalDefaultRead] at before after
  rw [before,after]
  by_cases zero : key.2.1=0
  · rcases key with ⟨q,hitG,t⟩
    change hitG=0 at zero
    subst hitG
    rw [ite_eq_left rfl]
    exact standalone_valid_header_fmm_M_core_shared_shape_g0_WHOLE_original_lookup
      vertices h x r hx hr xr k g rest c t shape table cache valid q
  · rw [ite_eq_right zero,Int.add_zero]
    exact ⟨standalone_valid_header_fmm_M_core_shared_shape_off_g0_lookup
      vertices.elements.length k g rest c table cache valid key zero,
      (standalone_valid_header_fmm_M_core_shared_shape_WHOLE_original_joint_models
        vertices h x r hx hr xr k g rest c key.2.2 shape table cache valid (fun _ => 0)).2⟩

end ReducibleFlow.Formal

