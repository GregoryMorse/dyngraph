module
public import FlatMarkedMultiLastReturnGZero

@[expose] public section

/-! Exact shared multi-last WHOLE original graph lookup and off-support interfaces. -/
namespace ReducibleFlow.Formal
open Classical

theorem standalone_valid_header_fmm_M_last_shared_g0_WHOLE_original_lookup
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length (((a,b)::rest)++[(k,g)]) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state)
    (q : Nat) :
    weightedTableLookup (standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).1 (q,0,t) =
        weightedTableLookup table (q,0,t)+
          ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
            (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=t then
              (if graphInDegree vertices graph.val.val.val r=q then (1:Int) else 0) else 0)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).2 := by
  have actual := standalone_valid_header_fmm_M_last_shared_guarded_shape_WHOLE_original_models
    vertices h x r hx hr xr a b rest k g c t shape table cache valid state stateValid (fun n => if n=q then 1 else 0)
  refine ⟨?_,actual.2⟩
  by_cases interior : 1≤k
  · let core := standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache
    let cone := (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1
    let mult := (flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0 * core.1
    have coreValid := (standalone_valid_header_fmm_M_last_core_coefficient_models c shape.2.1 cache valid).2
    have full := (standalone_valid_header_fmm_M_last_rows_query_native_models ((a,b)::(rest++[(k,g)])) c (1+k) mult
      (by omega) cone table core.2 coreValid (fun key => if key=(q,0,t) then 1 else 0)).1
    have slice := (standalone_valid_header_fmm_M_last_rows_query_native_models ((a,b)::(rest++[(k,g)])) c (1+k) mult
      (by omega) cone table core.2 coreValid (fun key => if key.2.2=t then (if key.1=q then 1 else 0) else 0)).1
    have same : (fun z => weightedTableObservation cone (fun j => if (z,0,j)=(q,0,t) then 1 else 0)) =
        (fun z => weightedTableObservation cone (fun j => if j=t then (if z=q then 1 else 0) else 0)) := by
      funext z
      apply congrArg (weightedTableObservation cone)
      funext j
      by_cases first : z=q <;> by_cases second : j=t <;> simp [Prod.mk.injEq,first,second]
    rw [same] at full
    have values := actual.1
    simp only [standaloneValidHeaderFMMMLastSharedShapeQuery,ite_eq_left interior,standaloneValidHeaderFMMMLastSharedRowsQuery] at values ⊢
    rw [slice] at values
    have coefficient := Int.add_left_cancel values
    rw [coefficient] at full
    exact full
  · have values := actual.1
    simp only [standaloneValidHeaderFMMMLastSharedShapeQuery,ite_eq_right interior] at values ⊢
    have zero := Int.add_left_cancel ((Int.add_zero _).trans values)
    rw [← zero,Int.add_zero]

public theorem lastGettersZeroObservation {K : Type} (table : FiniteWeightedTable K) :
    weightedTableObservation table (fun _ => 0)=0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_zero,Int.zero_add] at *
    exact ih

theorem standalone_valid_header_fmm_M_last_shared_off_g0_lookup {Other : Type}
    (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : StandaloneValidHeaderFMMP2bMKey) (off : key.2.1≠0) :
    weightedTableLookup (standaloneValidHeaderFMMMLastSharedShapeQuery n a b rest k g c cone table cache).1 key =
      weightedTableLookup table key := by
  unfold standaloneValidHeaderFMMMLastSharedShapeQuery
  split
  · unfold standaloneValidHeaderFMMMLastSharedRowsQuery standaloneValidHeaderFMMMLastRowsQuery weightedTableLookup
    rw [standalone_valid_header_fmm_M_last_rows_observation]
    have zero : (fun q => weightedTableObservation cone (fun t => if (q,0,t)=key then 1 else 0))=(fun _ => 0) := by
      funext q
      have noHit : ∀ t : Nat, (q,0,t)≠key := by
        intro t same
        exact off (congrArg (fun value : StandaloneValidHeaderFMMP2bMKey => value.2.1) same).symm
      simp only [ite_eq_right (noHit _),lastGettersZeroObservation]
    rw [zero,lastGettersZeroObservation,Int.mul_zero,Int.add_zero]
  · rfl

public theorem lastOriginalDefaultRead (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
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

theorem standalone_valid_header_fmm_M_last_shared_ALL_triple_WHOLE_original_default0_getters
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length (((a,b)::rest)++[(k,g)]) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).1.lookup key).getD 0 =
        (table.lookup key).getD 0+
          (if key.2.1=0 then ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
            (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=key.2.2 then
              (if graphInDegree vertices graph.val.val.val r=key.1 then (1:Int) else 0) else 0)).sum else 0) ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).2 := by
  let cone := (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1
  let queried := standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c cone table cache
  have newUnique := standalone_valid_header_fmm_M_last_shared_guarded_shape_unique vertices.elements.length a b rest k g c cone table unique cache
  have before := standalone_cfg_dictionary_read_whole_lookup table unique key
  have after := standalone_cfg_dictionary_read_whole_lookup queried.1 newUnique key
  rw [lastOriginalDefaultRead] at before after
  dsimp only [queried,cone] at after
  rw [before,after]
  by_cases zero : key.2.1=0
  · rcases key with ⟨q,hitG,t⟩
    change hitG=0 at zero
    subst hitG
    rw [ite_eq_left rfl]
    exact standalone_valid_header_fmm_M_last_shared_g0_WHOLE_original_lookup
      vertices h x r hx hr xr a b rest k g c t shape table cache valid state stateValid q
  · rw [ite_eq_right zero,Int.add_zero]
    exact ⟨standalone_valid_header_fmm_M_last_shared_off_g0_lookup vertices.elements.length a b rest k g c cone table cache key zero,
      (standalone_valid_header_fmm_M_last_shared_guarded_shape_WHOLE_original_models
        vertices h x r hx hr xr a b rest k g c key.2.2 shape table cache valid state stateValid (fun _ => 0)).2⟩

end ReducibleFlow.Formal

