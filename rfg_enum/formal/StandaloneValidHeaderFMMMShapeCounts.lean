module
public import StandaloneValidHeaderFMMMShapeAssembly

@[expose] public section

/-! Whole literal M shape table increments: original graph branch populations,
with the explicit reduced singleton source coordinates and FULL native keys intact. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def flatMarkedMCoreShapeTripleCount {V : Type} (vertices : FiniteListing V) (h x r : V)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (key : StandaloneValidHeaderFMMP2bMKey) : Int :=
  if key.2.1=0 then ((subtypeListing (flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c)
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val.val x v)=key.2.2)).elements.map
      (fun graph => if graphInDegree vertices graph.val.val.val.val r=key.1 then (1:Int) else 0)).sum else 0

noncomputable def flatMarkedMLastShapeTripleCount {V : Type} (vertices : FiniteListing V) (h x r : V)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat) (key : StandaloneValidHeaderFMMP2bMKey) : Int :=
  match rest.reverse with
  | [] => if 1≤k then
      (selectionSize (flatMarkedOriginalLastConeProfileGraphListing vertices h x r [] k g c).elements
        (fun graph => standaloneValidHeaderFMMMSinglePermute
          (flatMarkedSingleMGraphSourceKey vertices graph.val.val.val x r)=key) : Int) else 0
  | (lastK,lastG)::reversedFront =>
    if key.2.1=0 then ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((k,g)::reversedFront.reverse) lastK lastG c).elements.map
      (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=key.2.2 then
        (if graphInDegree vertices graph.val.val.val r=key.1 then (1:Int) else 0) else 0)).sum else 0

theorem standalone_valid_header_fmm_M_shape_WHOLE_original_ALL_triple_default0_counts
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (k g : Nat) (rest : List (Nat × Nat)) (c : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMShapeQuery vertices.elements.length k g rest c table cache).1.lookup key).getD 0 =
      (table.lookup key).getD 0+flatMarkedMCoreShapeTripleCount vertices h x r k g rest c key+
        flatMarkedMLastShapeTripleCount vertices h x r k g rest c key ∧
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMMShapeQuery vertices.elements.length k g rest c table cache).2 := by
  have allCache := standalone_valid_header_fmm_M_shape_query_WHOLE_joint_SM_models
    vertices h x r hx hr xr k g rest c shape table cache valid
  refine ⟨?_,allCache⟩
  let prepared := standaloneValidHeaderFMMMShapePreparedQuery vertices.elements.length k g rest c table cache
  have preparedValid := standalone_valid_header_fmm_M_shape_prepared_joint_SM_models
    vertices h x r hx hr xr k g rest c shape table cache valid
  have core := (standalone_valid_header_fmm_M_core_shared_shape_ALL_triple_WHOLE_original_default0_getters
    vertices h x r hx hr xr k g rest c shape table unique cache valid.1 key).1
  have coreCount : (prepared.2.1.lookup key).getD 0 =
      (table.lookup key).getD 0+flatMarkedMCoreShapeTripleCount vertices h x r k g rest c key := by
    rw [standalone_valid_header_fmm_M_shape_prepared_actual_core_stage]
    exact core
  have preparedUnique : (prepared.2.1.map Prod.fst).Nodup := by
    rw [standalone_valid_header_fmm_M_shape_prepared_actual_core_stage]
    exact standalone_valid_header_fmm_M_core_shared_shape_unique vertices.elements.length k g rest c table unique cache
  have captured := standalone_valid_header_fmm_M_shape_prepared_first_T vertices.elements.length k g rest c table cache
  unfold standaloneValidHeaderFMMMShapeQuery flatMarkedMLastShapeTripleCount
  dsimp only
  cases reversed : rest.reverse with
  | nil =>
    have empty : rest=[] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_nil] using same
    have oneShape : FlatMarkedLiteralShape vertices.elements.length [(k,g)] c := by simpa only [empty] using shape
    dsimp only
    by_cases interior : 1≤k
    · simp only [ite_eq_left interior]
      have one := standalone_valid_header_fmm_M_single_rows_query_ALL_source_triple_default0_getters
        vertices h x r hx hr xr k g c interior oneShape prepared.2.1 preparedUnique prepared.2.2 preparedValid key
      rw [coreCount] at one
      exact one
    · simp only [ite_eq_right interior,Int.add_zero]
      exact coreCount
  | cons last reversedFront =>
    rcases last with ⟨lastK,lastG⟩
    have restored : rest=reversedFront.reverse++[(lastK,lastG)] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_cons] using same
    have fullShape : FlatMarkedLiteralShape vertices.elements.length (((k,g)::reversedFront.reverse)++[(lastK,lastG)]) c := by
      simpa only [restored,List.cons_append] using shape
    have multi := (standalone_valid_header_fmm_M_last_shared_ALL_triple_WHOLE_original_default0_getters
      vertices h x r hx hr xr k g reversedFront.reverse lastK lastG c fullShape prepared.2.1 preparedUnique
      prepared.2.2 preparedValid (standaloneValidHeaderFMMSharedProject cache) valid.1.1.1 key).1
    rw [← captured,coreCount] at multi
    exact multi

end ReducibleFlow.Formal

