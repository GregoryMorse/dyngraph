module
public import StandaloneValidHeaderFMMMCoreOriginalGetters
public import StandaloneValidHeaderFMMMLastOriginalGetters

@[expose] public section

/-! Literal M shape assembly: ONE unconditional first-T query, core first,
then guarded singleton or multi-last branch sharing the captured first-T table. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMMShapePreparedQuery {Other : Type} (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let coned := standaloneValidHeaderFMMConeDegreeQuery (1+k) (standaloneValidHeaderFMMSharedProject cache)
  let prepared := standaloneValidHeaderFMMCacheAssemble
    (coned.2.dag.map (fun entry => (entry.1.2,entry.2))) coned.2.ssd (standaloneValidHeaderFMMCacheForeign cache)
  if 2≤c then
    let cores := standaloneValidHeaderFMMReturnCoreQuery c prepared
    let rows := standaloneValidHeaderFMMMCoreRowsQuery ((k,g)::rest) c
      ((flatMarkedLabelsNative (n-3) (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c)).getD 0) coned.1 cores.1 table
      (standaloneValidHeaderFMMSharedProject cores.2)
    (coned.1,rows.1,standaloneValidHeaderFMMCacheAssemble
      (rows.2.dag.map (fun entry => (entry.1.2,entry.2))) rows.2.ssd (standaloneValidHeaderFMMCacheForeign cores.2))
  else (coned.1,table,prepared)

theorem standalone_valid_header_fmm_M_shape_prepared_first_T {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache).1 =
      (standaloneValidHeaderFMMConeDegreeQuery (1+k) (standaloneValidHeaderFMMSharedProject cache)).1 := by
  unfold standaloneValidHeaderFMMMShapePreparedQuery
  split <;> rfl

theorem standalone_valid_header_fmm_M_shape_prepared_actual_core_stage {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache).2 =
      standaloneValidHeaderFMMMCoreSharedShapeQuery n k g rest c table cache := by
  unfold standaloneValidHeaderFMMMShapePreparedQuery standaloneValidHeaderFMMMCoreSharedShapeQuery
  split <;> rfl

theorem standalone_valid_header_fmm_M_shape_prepared_joint_SM_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMShapePreparedQuery vertices.elements.length k g rest c table cache).2.2 := by
  rw [standalone_valid_header_fmm_M_shape_prepared_actual_core_stage]
  have core := standalone_valid_header_fmm_M_core_shared_shape_WHOLE_original_joint_models
    vertices h x r hx hr xr k g rest c 0 shape table cache valid.1 (fun _ => 0)
  refine ⟨core.2,?_⟩
  intro n payload hit
  rw [standalone_valid_header_fmm_M_core_shared_shape_foreign_lookup vertices.elements.length k g rest c table cache ("sm3",n)
    (by change "sm3" ≠ "d"; decide) (by change "sm3" ≠ "s"; decide) (by change "sm3" ≠ "m3"; decide)] at hit
  exact valid.2 n payload hit

def standaloneValidHeaderFMMMShapeQuery {Other : Type} (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let prepared := standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache
  match rest.reverse with
  | [] => if 1≤k then standaloneValidHeaderFMMMSingleRowsQuery n k g c prepared.2.1 prepared.2.2 else prepared.2
  | (lastK,lastG)::reversedFront => standaloneValidHeaderFMMMLastSharedShapeQuery n k g reversedFront.reverse lastK lastG c
      prepared.1 prepared.2.1 prepared.2.2

theorem standalone_valid_header_fmm_M_shape_query_unique {Other : Type}
    (n k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (((standaloneValidHeaderFMMMShapeQuery n k g rest c table cache).1).map Prod.fst).Nodup := by
  have preparedUnique : (((standaloneValidHeaderFMMMShapePreparedQuery n k g rest c table cache).2.1).map Prod.fst).Nodup := by
    rw [standalone_valid_header_fmm_M_shape_prepared_actual_core_stage]
    exact standalone_valid_header_fmm_M_core_shared_shape_unique n k g rest c table unique cache
  unfold standaloneValidHeaderFMMMShapeQuery
  dsimp only
  cases rest.reverse with
  | nil =>
    dsimp only
    split
    · unfold standaloneValidHeaderFMMMSingleRowsQuery
      exact standalone_valid_header_fmm_M_single_rows_unique _ _ _ _ preparedUnique
    · exact preparedUnique
  | cons last reversedFront =>
    dsimp only
    exact standalone_valid_header_fmm_M_last_shared_guarded_shape_unique _ _ _ _ _ _ _ _ _ preparedUnique _

theorem standalone_valid_header_fmm_M_shape_query_WHOLE_joint_SM_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMShapeQuery vertices.elements.length k g rest c table cache).2 := by
  let prepared := standaloneValidHeaderFMMMShapePreparedQuery vertices.elements.length k g rest c table cache
  have preparedValid := standalone_valid_header_fmm_M_shape_prepared_joint_SM_models
    vertices h x r hx hr xr k g rest c shape table cache valid
  have captured := standalone_valid_header_fmm_M_shape_prepared_first_T vertices.elements.length k g rest c table cache
  unfold standaloneValidHeaderFMMMShapeQuery
  dsimp only
  cases reversed : rest.reverse with
  | nil =>
    have empty : rest=[] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_nil] using same
    have oneShape : FlatMarkedLiteralShape vertices.elements.length [(k,g)] c := by
      simpa only [empty] using shape
    dsimp only
    by_cases interior : 1≤k
    · simp only [ite_eq_left interior]
      exact (standalone_valid_header_fmm_M_single_rows_query_WHOLE_original_graph_models vertices h x r hx hr xr
        k g c interior oneShape prepared.2.1 prepared.2.2 preparedValid (fun _ => 0)).2
    · simp only [ite_eq_right interior]
      exact preparedValid
  | cons last reversedFront =>
    rcases last with ⟨lastK,lastG⟩
    have restored : rest=reversedFront.reverse++[(lastK,lastG)] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_cons] using same
    have fullShape : FlatMarkedLiteralShape vertices.elements.length (((k,g)::reversedFront.reverse)++[(lastK,lastG)]) c := by
      simpa only [restored,List.cons_append] using shape
    have multi := (standalone_valid_header_fmm_M_last_shared_guarded_shape_WHOLE_original_models
      vertices h x r hx hr xr k g reversedFront.reverse lastK lastG c 0 fullShape
      prepared.2.1 prepared.2.2 preparedValid (standaloneValidHeaderFMMSharedProject cache) valid.1.1.1 (fun _ => 0)).2
    rw [← captured] at multi
    exact multi

end ReducibleFlow.Formal

