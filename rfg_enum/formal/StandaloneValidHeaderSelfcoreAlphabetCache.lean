module
public import StandaloneValidHeaderSelfcoreMTableMemo
public import StandaloneValidHeaderFMMASharedHistories

@[expose] public section

/-! Actual A/FL/FS alphabet producers on the same extended d/s/m3/sm3
cache used by M/Is. Reuse proved operators and literal whole populations. -/
namespace ReducibleFlow.Formal
open Classical

public theorem assembledForeign {Other : Type} (state : StandaloneValidHeaderFMMSSDState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") :
    (standaloneValidHeaderFMMCacheAssemble (state.dag.map (fun e => (e.1.2,e.2)))
      state.ssd (standaloneValidHeaderFMMCacheForeign cache)).lookup key=cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append,List.lookup_append,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬(tag="d" ∨ tag="s") from fun hit => hit.elim notD notS),Option.none_or]

theorem standalone_valid_header_selfcore_SSD_assemble_complete_SM_models {Other : Type}
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMCacheAssemble (state.dag.map (fun e => (e.1.2,e.2)))
        state.ssd (standaloneValidHeaderFMMCacheForeign cache)) := by
  refine ⟨standalone_valid_header_fmm_SSD_assemble_joint_models state stateValid cache valid.1,?_⟩
  intro n payload found
  rw [assembledForeign state cache ("sm3",n) (by change "sm3"≠"d"; decide) (by change "sm3"≠"s"; decide)] at found
  exact valid.2 n payload found

theorem standalone_valid_header_selfcore_A_complete_SM_models {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMASharedQuery s cache).2 := by
  have result := standalone_valid_header_fmm_A_query_native s 0 (standaloneValidHeaderFMMSharedProject cache) valid.1.1.1
  exact standalone_valid_header_selfcore_SSD_assemble_complete_SM_models _ result.2 cache valid

theorem standalone_valid_header_selfcore_A_original_dictionary_and_SM_models
    {V Other : Type} (vertices : FiniteListing V) {h x : V} (different : x≠h) (s j : Nat)
    (size : vertices.elements.length=s+2) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    ((standaloneValidHeaderFMMASharedQuery s cache).1.lookup j).getD 0 =
      (finiteCardinality ⟨flatMarkedWholeDegreeValidGraphListing vertices h x j⟩ : Int) ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMASharedQuery s cache).2 := by
  refine ⟨?_,standalone_valid_header_selfcore_A_complete_SM_models s cache valid⟩
  rw [standalone_valid_header_fmm_A_shared_models s j cache valid.1.1 |>.1,
    ← size,← flat_marked_WHOLE_original_degree_native_shape_sum vertices different j]

theorem standalone_valid_header_selfcore_FL_complete_SM_models {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedMarkedQuery n cache).2 := by
  have result := standalone_valid_header_fmm_marked_query_models n (standaloneValidHeaderFMMSharedProject cache) valid.1.1.1
  exact standalone_valid_header_selfcore_SSD_assemble_complete_SM_models _ result.2 cache valid

theorem standalone_valid_header_selfcore_FL_WHOLE_original_and_SM_models
    {V Other : Type} (vertices : FiniteListing V) {h x : V} (different : x≠h)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).1=
      finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).2 := by
  exact ⟨standalone_valid_header_fmm_marked_query_WHOLE_original_count vertices different
    (standaloneValidHeaderFMMSharedProject cache) valid.1.1.1,
    standalone_valid_header_selfcore_FL_complete_SM_models vertices.elements.length cache valid⟩

def standaloneValidHeaderSelfcoreFSSharedQuery {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Int × StandaloneValidHeaderFMMSMSharedCache Other :=
  let before := standaloneValidHeaderFMMSharedProject cache
  let result := standaloneEverywhereFlatStrongQuery (s+1) before.dag
  let updated : StandaloneValidHeaderFMMSSDState := ⟨result.2,before.ssd⟩
  (result.1,standaloneValidHeaderFMMCacheAssemble (updated.dag.map (fun e => (e.1.2,e.2)))
    updated.ssd (standaloneValidHeaderFMMCacheForeign cache))

theorem standalone_valid_header_selfcore_FS_WHOLE_count_and_SM_models {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderSelfcoreFSSharedQuery s cache).1=(FlatStrongNumber (s+1) : Int) ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderSelfcoreFSSharedQuery s cache).2 := by
  have result := standalone_everywhere_flat_strong_query_models (s+1) (by omega)
    (standaloneValidHeaderFMMSharedProject cache).dag valid.1.1.1.1
  refine ⟨result.1,?_⟩
  exact standalone_valid_header_selfcore_SSD_assemble_complete_SM_models
    ⟨(standaloneEverywhereFlatStrongQuery (s+1) (standaloneValidHeaderFMMSharedProject cache).dag).2,
      (standaloneValidHeaderFMMSharedProject cache).ssd⟩
    ⟨result.2,valid.1.1.1.2⟩ cache valid

theorem standalone_valid_header_selfcore_FS_foreign_lookup {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") :
    (standaloneValidHeaderSelfcoreFSSharedQuery s cache).2.lookup key=cache.lookup key :=
  assembledForeign _ cache key notD notS

theorem standalone_valid_header_selfcore_FL_zero_complete_SM_boundary {Other : Type}
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSharedMarkedQuery 0 cache).1=0 ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedMarkedQuery 0 cache).2 := by
  exact ⟨congrArg Prod.fst (standalone_valid_header_fmm_marked_query_zero
    (standaloneValidHeaderFMMSharedProject cache)),standalone_valid_header_selfcore_FL_complete_SM_models 0 cache valid⟩

theorem standalone_valid_header_selfcore_FL_one_complete_SM_boundary {Other : Type}
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSharedMarkedQuery 1 cache).1=0 ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedMarkedQuery 1 cache).2 := by
  exact ⟨congrArg Prod.fst (standalone_valid_header_fmm_marked_query_one
    (standaloneValidHeaderFMMSharedProject cache)),standalone_valid_header_selfcore_FL_complete_SM_models 1 cache valid⟩

end ReducibleFlow.Formal

