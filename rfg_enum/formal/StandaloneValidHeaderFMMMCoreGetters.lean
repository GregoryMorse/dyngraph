module
public import StandaloneValidHeaderFMMMCoreRows

@[expose] public section

/-! ALL triple/default-zero interfaces of the actual M core branch. -/
namespace ReducibleFlow.Formal
open Classical

public theorem coreGetterZeroObservation {K : Type} (table : FiniteWeightedTable K) :
    weightedTableObservation table (fun _ => 0)=0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_zero,Int.zero_add] at *
    exact ih

theorem standalone_valid_header_fmm_M_core_rows_off_g0_lookup
    (kg : List (Nat × Nat)) (c mult : Nat) (cone : FiniteWeightedTable Nat)
    (entries : FiniteWeightedTable (Nat × Nat))
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (key : StandaloneValidHeaderFMMP2bMKey) (off : key.2.1 ≠ 0) :
    weightedTableLookup (standaloneValidHeaderFMMMCoreRowsQuery kg c mult cone entries table state).1 key =
      weightedTableLookup table key := by
  have rows := (standalone_valid_header_fmm_M_core_rows_query_models kg c mult cone entries table state valid
    (fun other => if other=key then 1 else 0)).1
  have zero : (fun pair : Nat × Nat => standaloneValidHeaderFMMReturnCompletionSource kg c pair.2 true *
      weightedTableObservation cone (fun t => if (pair.1,0,t)=key then 1 else 0)) = (fun _ => 0) := by
    funext pair
    have noHit : ∀ t : Nat, (pair.1,0,t) ≠ key := by
      intro t same
      exact off (congrArg (fun value : StandaloneValidHeaderFMMP2bMKey => value.2.1) same).symm
    simp only [ite_eq_right (noHit _),coreGetterZeroObservation,Int.mul_zero]
  rw [zero,coreGetterZeroObservation,Int.mul_zero,Int.add_zero] at rows
  exact rows

theorem standalone_valid_header_fmm_M_core_rows_g0_WHOLE_literal_lookup
    (k g : Nat) (rest : List (Nat × Nat)) (c t mult : Nat) (positive : 0 < c)
    {CacheOther V : Type} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache) (q : Nat)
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
    weightedTableLookup queried.1 (q,0,t) =
      weightedTableLookup table (q,0,t) +
        (mult:Int)*
      ((subtypeListing (flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r)
        (fun code => degree code.val=t)).elements.map (fun code =>
          (if graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
            (frame.physical (labels.forward (some r)))=q then (1:Int) else 0) )).sum ∧ StandaloneValidHeaderFMMSSDCacheModels queried.2 := by
  let cone := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
  have validCone := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)).2.2
  have actual := standalone_valid_header_fmm_M_core_rows_FIRST_degree_WHOLE_literal_models
    k g rest c t mult positive vertices h allocation interiors labels roots r cache cacheValid (fun n => if n=q then 1 else 0) table state valid
  have raw := (standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult cone.1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table cone.2 validCone
    (fun key => if key=(q,0,t) then 1 else 0)).1
  have projected := (standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult cone.1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table cone.2 validCone
    (fun key => if key.2.2=t then (if key.1=q then 1 else 0) else 0)).1
  have same : (fun key : Nat × Nat => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
      weightedTableObservation cone.1 (fun j => if (key.1,0,j)=(q,0,t) then 1 else 0)) =
      (fun key => standaloneValidHeaderFMMReturnCompletionSource ((k,g)::rest) c key.2 true *
        weightedTableObservation cone.1 (fun j => if j=t then (if key.1=q then 1 else 0) else 0)) := by
    funext key
    congr 1
    apply congrArg (weightedTableObservation cone.1)
    funext j
    by_cases first : key.1=q <;> by_cases second : j=t <;> simp [Prod.mk.injEq,first,second]
  rw [same] at raw
  refine ⟨?_,actual.2⟩
  have values := actual.1
  change weightedTableLookup _ (q,0,t) = weightedTableLookup table (q,0,t) + _ at raw
  dsimp only [cone] at raw projected
  dsimp only at values
  rw [projected] at values
  have coefficients := Int.add_left_cancel values
  rw [coefficients] at raw
  exact raw

public theorem coreGetterDefaultRead (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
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

theorem standalone_valid_header_fmm_M_core_rows_ALL_triple_default0_getters
    (k g : Nat) (rest : List (Nat × Nat)) (c mult : Nat) (positive : 0 < c)
    {CacheOther V : Type} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k,g)::rest) c))
    {Other : Type} (interiors : FiniteListing Other)
    (labels : LabelIso (Option Other) (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).Carrier)
    (roots : labels.forward none = (flatMarkedActualTerminalCoreFrame ((k,g)::rest) c vertices h allocation (fun _ => False)).entry)
    (r : Other) (cache : StandaloneValidHeaderFMMMarkedSharedCache CacheOther)
    (cacheValid : StandaloneValidHeaderFMMSharedM3Models cache) (key : StandaloneValidHeaderFMMP2bMKey)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    let kg := (k,g)::rest
    let frame := flatMarkedActualTerminalCoreFrame kg c vertices h allocation (fun _ => False)
    let degree := fun code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code =>
      selectionSize vertices.elements (fun v => ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark v)
    let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
    let queried := standaloneValidHeaderFMMMCoreRowsQuery kg c mult coned.1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2
    (queried.1.lookup key).getD 0 =
      (table.lookup key).getD 0 +
        (if key.2.1=0 then (mult:Int)*
      ((subtypeListing (flatMarkedLiteralCoreReturnListing kg c vertices h allocation labels r)
        (fun code => degree code.val=key.2.2)).elements.map (fun code =>
          (if graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code.val.val).val
            (frame.physical (labels.forward (some r)))=key.1 then (1:Int) else 0) )).sum else 0) ∧ StandaloneValidHeaderFMMSSDCacheModels queried.2 := by
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
  let queried := standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c mult coned.1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2
  have validCone := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid (fun _ => 0)).2.2
  have newUnique := standalone_valid_header_fmm_M_core_rows_query_unique ((k,g)::rest) c mult coned.1
    (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table unique coned.2
  have old := standalone_cfg_dictionary_read_whole_lookup table unique key
  have updated := standalone_cfg_dictionary_read_whole_lookup queried.1 newUnique key
  rw [coreGetterDefaultRead] at old updated
  dsimp only
  dsimp only [queried,coned] at updated
  rw [old,updated]
  by_cases zero : key.2.1=0
  · rcases key with ⟨q,hitG,t⟩
    change hitG=0 at zero
    subst hitG
    rw [ite_eq_left rfl]
    exact standalone_valid_header_fmm_M_core_rows_g0_WHOLE_literal_lookup
      k g rest c t mult positive vertices h allocation interiors labels roots r cache cacheValid q table state valid
  · rw [ite_eq_right zero,Int.add_zero]
    have unchanged := standalone_valid_header_fmm_M_core_rows_off_g0_lookup ((k,g)::rest) c mult coned.1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2 validCone key zero
    exact ⟨unchanged,(standalone_valid_header_fmm_M_core_rows_query_models ((k,g)::rest) c mult coned.1
      (standaloneValidHeaderFMMReturnCoreQuery c cache).1 table coned.2 validCone (fun _ => 0)).2⟩

end ReducibleFlow.Formal

