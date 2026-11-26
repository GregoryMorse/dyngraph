module
public import FlatMarkedOriginalSingleMCount

@[expose] public section

/-! Literal singleton-last-cone branch of _fmm_M: FlatStrong then Y/portal
then P2bM, with the source (qH,g,tH) permutation and zero-suppressed adds.
The preceding unconditional cT/core stages and other M branches remain separate. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMMSinglePermute (key : StandaloneValidHeaderFMMP2bMKey) :
    StandaloneValidHeaderFMMP2bMKey := (key.2.2,key.2.1,key.1)

def standaloneValidHeaderFMMMAdd (key : StandaloneValidHeaderFMMP2bMKey) (weight : Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  if weight=0 then table else weightedTableInsert (key,weight) table

public theorem singleMAddObservation (key : StandaloneValidHeaderFMMP2bMKey) (weight : Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMAdd key weight table) observe =
      weightedTableObservation table observe + weight*observe key := by
  unfold standaloneValidHeaderFMMMAdd
  by_cases zero : weight=0
  · rw [ite_eq_left zero,zero,Int.zero_mul,Int.add_zero]
  · rw [ite_eq_right zero,weighted_table_insert_observation]

public theorem singleMAddUnique (key : StandaloneValidHeaderFMMP2bMKey) (weight : Int)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMMAdd key weight table).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMMAdd
  split
  · exact unique
  · have added := standalone_cfg_dictionary_write_unique (key,standaloneCfgDictionaryRead table key+weight) table unique
    rw [standalone_cfg_dictionary_assignment_as_increment] at added
    exact added

def standaloneValidHeaderFMMMSingleRows (mult rest : Nat) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey
  | [], table => table
  | entry :: tail, table => standaloneValidHeaderFMMMSingleRows mult rest tail
      (standaloneValidHeaderFMMMAdd (standaloneValidHeaderFMMMSinglePermute entry.1) ((mult:Int)*(rest:Int)*entry.2) table)

theorem standalone_valid_header_fmm_M_single_rows_observation (mult rest : Nat)
    (entries table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMSingleRows mult rest entries table) observe =
      weightedTableObservation table observe + (mult:Int)*(rest:Int)*
        weightedTableObservation entries (fun key => observe (standaloneValidHeaderFMMMSinglePermute key)) := by
  induction entries generalizing table with
  | nil => simp only [standaloneValidHeaderFMMMSingleRows,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons entry tail ih =>
    rw [standaloneValidHeaderFMMMSingleRows,ih,singleMAddObservation]
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem standalone_valid_header_fmm_M_single_rows_unique (mult rest : Nat)
    (entries table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMMSingleRows mult rest entries table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons entry tail ih => exact ih _ (singleMAddUnique _ _ table unique)

def standaloneValidHeaderFMMMSingleCoefficientQuery {Other : Type} (g c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let state := standaloneValidHeaderFMMSharedProject cache
  let core := standaloneEverywhereFlatStrongQuery c state.dag
  let y := standaloneValidHeaderFMMYQuery g c ⟨core.2,state.ssd⟩
  (core.1.toNat * (y.1.toNat * (((1:Nat) <<< c) - (if g=0 then 1 else 0))),
    standaloneValidHeaderFMMCacheAssemble (y.2.dag.map (fun entry => (entry.1.2,entry.2))) y.2.ssd
      (standaloneValidHeaderFMMCacheForeign cache))

public theorem coefficientForeign {Other : Type} (g c : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : String × Nat) (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") :
    (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold standaloneValidHeaderFMMMSingleCoefficientQuery standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append,List.lookup_append,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬ (tag="d" ∨ tag="s") from fun hit => hit.elim notD notS),Option.none_or]

theorem standalone_valid_header_fmm_M_single_coefficient_query_models {Other : Type} (g c : Nat)
    (positive : 0<c) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).1 =
      FlatStrongNumber c * (flatMarkedLimboNative g c * (2^c-(if g=0 then 1 else 0))) ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).2 := by
  have core := standalone_everywhere_flat_strong_query_models c positive
    (standaloneValidHeaderFMMSharedProject cache).dag valid.1.1.1.1
  let state : StandaloneValidHeaderFMMSSDState :=
    ⟨(standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).2,
      (standaloneValidHeaderFMMSharedProject cache).ssd⟩
  have stateValid : StandaloneValidHeaderFMMSSDCacheModels state := ⟨core.2,valid.1.1.1.2⟩
  have y := standalone_valid_header_fmm_y_query_models g c state stateValid
  refine ⟨?_,standalone_valid_header_fmm_SSD_assemble_joint_models _ y.2 cache valid.1,?_⟩
  · change (standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).1.toNat *
      ((standaloneValidHeaderFMMYQuery g c state).1.toNat * _) = _
    rw [core.1,y.1,Int.toNat_natCast,Int.toNat_natCast,Nat.one_shiftLeft]
  · intro n payload hit
    rw [coefficientForeign g c cache ("sm3",n) (by change "sm3" ≠ "d"; decide)
      (by change "sm3" ≠ "s"; decide)] at hit
    exact valid.2 n payload hit

def standaloneValidHeaderFMMMSinglePreparedQuery {Other : Type} (k g c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Nat × FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let coefficient := standaloneValidHeaderFMMMSingleCoefficientQuery g c cache
  let p2 := standaloneValidHeaderFMMP2bMQuery (1+k) coefficient.2
  (coefficient.1,p2.1,p2.2)

def standaloneValidHeaderFMMMSingleRowsQuery {Other : Type} (n k g c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let mult := (flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups [] k g c)).getD 0
  let prepared := standaloneValidHeaderFMMMSinglePreparedQuery k g c cache
  (standaloneValidHeaderFMMMSingleRows mult prepared.1 prepared.2.1 table,prepared.2.2)

theorem standalone_valid_header_fmm_M_single_rows_query_WHOLE_original_graph_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g c : Nat) (interior : 1≤k) (shape : FlatMarkedLiteralShape vertices.elements.length [(k,g)] c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMSingleRowsQuery vertices.elements.length k g c table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements.map (fun graph =>
          observe (standaloneValidHeaderFMMMSinglePermute (flatMarkedSingleMGraphSourceKey vertices graph.val.val.val x r)))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMSingleRowsQuery vertices.elements.length k g c table cache).2 := by
  have coefficient := standalone_valid_header_fmm_M_single_coefficient_query_models g c shape.2.1 cache valid
  have p2 := standalone_valid_header_fmm_P2bM_actual_sm3_source_query_models (1+k) (by omega)
    (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).2 coefficient.2 (fun key => observe (standaloneValidHeaderFMMMSinglePermute key))
  have counted := standalone_valid_header_fmm_single_M_WHOLE_original_profile_native_count
    vertices h x r hx hr xr k g c interior shape (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).2 coefficient.2
    (fun key => observe (standaloneValidHeaderFMMMSinglePermute key))
  refine ⟨?_,p2.2⟩
  change weightedTableObservation (standaloneValidHeaderFMMMSingleRows _ _ _ table) observe = _
  rw [standalone_valid_header_fmm_M_single_rows_observation]
  change weightedTableObservation table observe + _ = _
  dsimp only [standaloneValidHeaderFMMMSinglePreparedQuery]
  rw [coefficient.1]
  apply congrArg (fun value => weightedTableObservation table observe + value)
  simpa only [Int.natCast_mul,Int.mul_assoc] using counted.symm

public theorem singleMDefaultRead (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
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

public theorem singleMIndicatorSum {A : Type} (items : List A) (P : A → Prop) [DecidablePred P] :
    (items.map (fun a => if P a then (1:Int) else 0)).sum = (selectionSize items P : Int) := by
  induction items with
  | nil => rfl
  | cons a tail ih =>
    by_cases hit : P a <;> simp [selectionSize,hit,ih,Int.add_comm]

theorem standalone_valid_header_fmm_M_single_rows_query_ALL_source_triple_default0_getters
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g c : Nat) (interior : 1≤k) (shape : FlatMarkedLiteralShape vertices.elements.length [(k,g)] c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMSingleRowsQuery vertices.elements.length k g c table cache).1.lookup key).getD 0 =
      (table.lookup key).getD 0 +
        (selectionSize (flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements (fun graph =>
          standaloneValidHeaderFMMMSinglePermute (flatMarkedSingleMGraphSourceKey vertices graph.val.val.val x r) = key) : Int) := by
  have outputUnique := standalone_valid_header_fmm_M_single_rows_unique
    ((flatMarkedLabelsNative (vertices.elements.length-3) (flatMarkedLastConeLabelGroups [] k g c)).getD 0)
    (standaloneValidHeaderFMMMSinglePreparedQuery k g c cache).1
    (standaloneValidHeaderFMMMSinglePreparedQuery k g c cache).2.1 table unique
  have counts := (standalone_valid_header_fmm_M_single_rows_query_WHOLE_original_graph_models
    vertices h x r hx hr xr k g c interior shape table cache valid (fun other => if other=key then 1 else 0)).1
  have old := standalone_cfg_dictionary_read_whole_lookup table unique key
  have updated := standalone_cfg_dictionary_read_whole_lookup
    (standaloneValidHeaderFMMMSingleRowsQuery vertices.elements.length k g c table cache).1 outputUnique key
  rw [singleMDefaultRead] at old updated
  rw [old,updated]
  exact counts.trans (congrArg (fun value => weightedTableLookup table key+value) (singleMIndicatorSum _ _))

theorem standalone_valid_header_fmm_M_single_rows_query_foreign_lookup {Other : Type} (n k g c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : String × Nat) (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMMSingleRowsQuery n k g c table cache).2.lookup key = cache.lookup key :=
  (standalone_valid_header_fmm_P2bM_actual_query_foreign_lookup (1+k)
    (standaloneValidHeaderFMMMSingleCoefficientQuery g c cache).2 key notD notM notSM).trans
      (coefficientForeign g c cache key notD notS)

end ReducibleFlow.Formal

