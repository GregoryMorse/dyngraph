module
public import StandaloneValidHeaderFMMMCoreShared

@[expose] public section

/-! Actual original graph g=0 and shared M core off-support lookups. -/
namespace ReducibleFlow.Formal
open Classical

theorem flat_marked_original_terminal_return_profile_first_mark_g_zero
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (graph : {graph : FlatMarkedWholeProfileGraph vertices h x ((k,g)::rest) c //
      FlatMarkedCanonicalTerminalReturnProfile vertices h x r ((k,g)::rest) c graph}) :
    ¬ graph.val.val.val x r := by
  have core := flat_marked_actual_terminal_return_tag_forces_core_guard ((k,g)::rest) c vertices h r
    (flatMarkedWholeGraphToCode vertices h x ((k,g)::rest) c graph.val).val.1 graph.property.1
  let labels := flatMarkedOriginalReturnProfileLabels vertices h x r hx hr xr k g rest c core
  let coordinates := labels.forward graph
  have assembled := flat_marked_original_return_profile_labels_graph_preserved vertices h x r hx hr xr k g rest c core graph
  have mark : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h coordinates.1.val).mark=x :=
    (coordinates.1.property.1 _).mp
      ((flat_marked_recursive_frame_first_portal vertices h k g c rest coordinates.1.val _).mpr rfl)
  have noEdge := flat_marked_first_mark_terminal_interior_return_g_zero k g rest c vertices h coordinates.1.val r
    (Or.inr coordinates.1.property.2) (Ne.symm hr) coordinates.2.val
  intro edge
  apply noEdge
  rw [mark]
  have same := congrArg (fun E : FlatStrongGraph V h => E.val x r) assembled
  exact same.symm ▸ edge

theorem standalone_valid_header_fmm_M_core_shared_shape_off_g0_lookup {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) (off : key.2.1≠0) :
    weightedTableLookup (standaloneValidHeaderFMMMCoreSharedShapeQuery n k g rest c table cache).1 key =
      weightedTableLookup table key := by
  let state := standaloneValidHeaderFMMSharedProject cache
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) state
  let prepared := standaloneValidHeaderFMMCacheAssemble
    (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
  have coneValid := (standalone_valid_header_fmm_cone_degree_query_models (1+k) (by omega) state valid.1.1 (fun _ => 0)).2.2
  have preparedValid := standalone_valid_header_fmm_SSD_assemble_joint_models coned.2 coneValid cache valid
  by_cases core : 2≤c
  · let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    have coresValid : StandaloneValidHeaderFMMJointCacheModels cores.2 :=
      standalone_valid_header_fmm_shared_m3_joint_models (c-1) prepared preparedValid
    have unchanged := standalone_valid_header_fmm_M_core_rows_off_g0_lookup ((k,g)::rest) c
      ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2) coresValid.1.1 key off
    simpa only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_left core] using unchanged
  · simp only [standaloneValidHeaderFMMMCoreSharedShapeQuery,ite_eq_right core]

public theorem coreSupportDefaultRead (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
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

theorem standalone_valid_header_fmm_M_core_shared_shape_off_g0_default0_getter {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) (off : key.2.1≠0) :
    ((standaloneValidHeaderFMMMCoreSharedShapeQuery n k g rest c table cache).1.lookup key).getD 0 =
      (table.lookup key).getD 0 := by
  have outputUnique := standalone_valid_header_fmm_M_core_shared_shape_unique n k g rest c table unique cache
  have before := standalone_cfg_dictionary_read_whole_lookup table unique key
  have after := standalone_cfg_dictionary_read_whole_lookup
    (standaloneValidHeaderFMMMCoreSharedShapeQuery n k g rest c table cache).1 outputUnique key
  rw [coreSupportDefaultRead] at before after
  exact after.trans ((standalone_valid_header_fmm_M_core_shared_shape_off_g0_lookup n k g rest c table cache valid key off).trans before.symm)

end ReducibleFlow.Formal

