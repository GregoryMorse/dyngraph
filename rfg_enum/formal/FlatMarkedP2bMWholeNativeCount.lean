module
public import StandaloneValidHeaderFMMP2bMSource

@[expose] public section

/-! Whole literal P2bM graph/shooter population equals the actual source
query for every reduced triple key. No finite key window is used. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def flatMarkedP2bMPhysicalSourceKey {V : Type} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) (bits : CoverPredicate
      (fun v => Sink graph.val.val.val v ∨ OnlyOutputNeighbor graph.val.val.val (.inr r) v)) :
    StandaloneValidHeaderFMMP2bMKey :=
  standaloneValidHeaderFMMP2bMSourceKey (flatMarkedP2LiteralGraphKey vertices r graph) (decide (bits.val (.inl ())))

public theorem p2bMConstantSum {A : Type} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int)*value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem flat_marked_P2bM_actual_root_shooter_WHOLE_source_observation
    {V : Type} (vertices : FiniteListing V) (r : V) (graph : FixedSourceMarkedSinkDAG V r)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    ((flatMarkedP2ShooterListing vertices r graph).elements.map (fun bits =>
      observe (flatMarkedP2bMPhysicalSourceKey vertices r graph bits))).sum =
      (standaloneValidHeaderFMMP2bMBase (sumListing unitListing vertices).elements.length
        (flatMarkedP2LiteralGraphKey vertices r graph) : Int) *
      ((standaloneValidHeaderFMMP2bMShots (flatMarkedP2LiteralGraphKey vertices r graph)).map
        (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey (flatMarkedP2LiteralGraphKey vertices r graph) shot))).sum := by
  let key := flatMarkedP2LiteralGraphKey vertices r graph
  let covers := flatMarkedP2ShooterListing vertices r graph
  let on := flatMarkedP2RootShooterListing vertices r graph true
  let off := flatMarkedP2RootShooterListing vertices r graph false
  let trueValue := observe (standaloneValidHeaderFMMP2bMSourceKey key true)
  let falseValue := observe (standaloneValidHeaderFMMP2bMSourceKey key false)
  have onSum := weighted_subtype_sum_integer covers (fun bits => bits.val (.inl ())) (fun _ => trueValue)
  have offSum := weighted_subtype_sum_integer covers (fun bits => ¬ bits.val (.inl ())) (fun _ => falseValue)
  change (on.elements.map (fun _ => trueValue)).sum =
    (covers.elements.map (fun bits => if bits.val (.inl ()) then trueValue else 0)).sum at onSum
  change (off.elements.map (fun _ => falseValue)).sum =
    (covers.elements.map (fun bits => if ¬ bits.val (.inl ()) then falseValue else 0)).sum at offSum
  have separate : ((covers.elements.map (fun bits => observe (flatMarkedP2bMPhysicalSourceKey vertices r graph bits))).sum) =
      (on.elements.map (fun _ => trueValue)).sum + (off.elements.map (fun _ => falseValue)).sum := by
    rw [onSum,offSum,← sum_map_add_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro bits member
    by_cases shot : bits.val (.inl ())
    · simp [flatMarkedP2bMPhysicalSourceKey,shot,trueValue,falseValue,key]
    · simp [flatMarkedP2bMPhysicalSourceKey,shot,trueValue,falseValue,key]
  have counts := flat_marked_P2_root_shooter_WHOLE_literal_count vertices r graph
  rw [separate,p2bMConstantSum,p2bMConstantSum,
    ← cardinality_from_listing ⟨on⟩ on,← cardinality_from_listing ⟨off⟩ off,counts.1,counts.2]
  change _ = (standaloneValidHeaderFMMP2bMBase _ key : Int) *
    ((standaloneValidHeaderFMMP2bMShots key).map (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey key shot))).sum
  unfold standaloneValidHeaderFMMP2bMBase standaloneValidHeaderFMMP2bMShots
  change _ = (2 ^ ((sumListing unitListing vertices).elements.length -
    selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val.val) -
    graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r - 1) : Nat) *
    ((if decide (OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ())) then [true] else [false,true]).map
      (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey key shot))).sum
  by_cases forced : OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ())
  · simp [forced,trueValue,falseValue]
  · simp [forced,trueValue,falseValue,Int.mul_add,Int.add_comm]

theorem standalone_valid_header_fmm_P2bM_query_WHOLE_literal_graph_shooter_count {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 observe =
      ((flatMarkedP2WholeShooterListing k).elements.map (fun code =>
        observe (flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2bMQuery (k+2) cache).2 := by
  let vertices := optionListing (finListing k)
  let graphs := fixedSourceMarkedSinkDAGListing vertices none
  let shooters := fun graph : FixedSourceMarkedSinkDAG (Option (Fin k)) none => flatMarkedP2ShooterListing vertices none graph
  let value := fun key => (standaloneValidHeaderFMMP2bMBase (k+2) key : Int) *
    ((standaloneValidHeaderFMMP2bMShots key).map (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey key shot))).sum
  have child := standalone_valid_header_fmm_sm3_memo_query_models (k+2) (by omega) cache valid
  have same : ∀ key, weightedTableLookup (standaloneValidHeaderFMMSMQuery (k+2) cache).1 key =
      weightedTableLookup (flatMarkedP2LiteralGraphTable k) key := by
    rintro ⟨d,l,e,hit,o,only⟩
    rw [← standalone_cfg_dictionary_read_whole_lookup _ child.1.1,
      standalone_valid_header_fmm_sm3_memo_ALL_default_zero_literal_getters _ (by omega) cache valid,
      flat_marked_P2_literal_graph_table_ALL_six_key_lookup]
  have table := weighted_table_lookup_observation_ext _ _ same value
  have native := standalone_valid_header_fmm_P2bM_actual_rows_source_observation (k+2)
    (standaloneValidHeaderFMMSMQuery (k+2) cache).1 [] observe
  simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_add] at native
  have all := weighted_sigma_sum_integer graphs shooters (fun code =>
    observe (flatMarkedP2bMPhysicalSourceKey vertices none code.1 code.2))
  have inner : (graphs.elements.map (fun graph =>
      ((shooters graph).elements.map (fun bits => observe (flatMarkedP2bMPhysicalSourceKey vertices none graph bits))).sum)).sum =
      weightedTableObservation (flatMarkedP2LiteralGraphTable k) value := by
    unfold weightedTableObservation flatMarkedP2LiteralGraphTable
    simp only [List.map_map,Function.comp_def,Int.one_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph member
    have counted := flat_marked_P2bM_actual_root_shooter_WHOLE_source_observation vertices none graph observe
    have size : (sumListing unitListing vertices).elements.length = k+2 := by
      simp only [vertices,sumListing,unitListing,List.length_append,List.length_map,List.length_cons,List.length_nil,
        option_listing_size,fin_listing_length]
      omega
    rw [size] at counted
    exact counted
  refine ⟨?_,child.2⟩
  exact native.trans (table.trans (inner.symm.trans all.symm))

theorem flat_marked_P2bM_FULL_key_literal_degrees
    {V : Type} (vertices : FiniteListing V) (r : V) (graph : FixedSourceMarkedSinkDAG V r)
    (bits : CoverPredicate (fun v => Sink graph.val.val.val v ∨ OnlyOutputNeighbor graph.val.val.val (.inr r) v)) :
    standaloneValidHeaderFMMP2bMFullKey (flatMarkedP2LiteralGraphKey vertices r graph) (decide (bits.val (.inl ()))) =
      (selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val.val (.inl ()) v) +
        bitValue (decide (bits.val (.inl ()))),
        bitValue (decide (graph.val.val.val (.inl ()) (.inr r))),
        graphInDegree (sumListing unitListing vertices) graph.val.val.val (.inr r)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact (flat_marked_P2_return_FULL_indegree vertices r graph).symm

theorem flat_marked_P2bM_actual_source_FULL_literal_degrees_lossless
    {V : Type} (vertices : FiniteListing V) (r : V) (graph : FixedSourceMarkedSinkDAG V r)
    (bits : CoverPredicate (fun v => Sink graph.val.val.val v ∨ OnlyOutputNeighbor graph.val.val.val (.inr r) v)) :
    let key := flatMarkedP2bMPhysicalSourceKey vertices r graph bits
    (key.1+key.2.1,key.2.1,key.2.2+key.2.1) =
      (selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val.val (.inl ()) v) +
        bitValue (decide (bits.val (.inl ()))),
        bitValue (decide (graph.val.val.val (.inl ()) (.inr r))),
        graphInDegree (sumListing unitListing vertices) graph.val.val.val (.inr r)) := by
  exact (standalone_valid_header_fmm_P2bM_actual_literal_graph_FULL_reduced_lossless
    vertices r graph (decide (bits.val (.inl ())))).symm.trans
      (flat_marked_P2bM_FULL_key_literal_degrees vertices r graph bits)

public theorem p2bMIndicatorSum {A : Type} (items : List A) (P : A → Prop) [DecidablePred P] :
    (items.map (fun a => if P a then (1 : Int) else 0)).sum = (selectionSize items P : Int) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    by_cases hit : P a <;> simp [selectionSize,hit,ih,Int.add_comm]

public theorem p2bMDefaultRead (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (key : StandaloneValidHeaderFMMP2bMKey) : standaloneCfgDictionaryRead table key = (table.lookup key).getD 0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨other,weight⟩
    by_cases same : other = key
    · subst other; simp [standaloneCfgDictionaryRead]
    · simp only [standaloneCfgDictionaryRead,ite_eq_right same,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact ih

theorem standalone_valid_header_fmm_P2bM_query_ALL_triple_native_lookup {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    weightedTableLookup (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 key =
      (selectionSize (flatMarkedP2WholeShooterListing k).elements (fun code =>
        flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2 = key) : Int) := by
  have counted := (standalone_valid_header_fmm_P2bM_query_WHOLE_literal_graph_shooter_count
    k cache valid (fun other => if other = key then 1 else 0)).1
  exact counted.trans (p2bMIndicatorSum _ _)

theorem standalone_valid_header_fmm_P2bM_query_ALL_triple_native_default0_getters {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMP2bMQuery (k+2) cache).1.lookup key).getD 0 =
      (selectionSize (flatMarkedP2WholeShooterListing k).elements (fun code =>
        flatMarkedP2bMPhysicalSourceKey (optionListing (finListing k)) none code.1 code.2 = key) : Int) := by
  have unique := standalone_valid_header_fmm_P2bM_actual_rows_unique (k+2)
    (standaloneValidHeaderFMMSMQuery (k+2) cache).1 [] (by simp only [List.map_nil,List.nodup_nil])
  have read := standalone_cfg_dictionary_read_whole_lookup
    (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 unique key
  rw [p2bMDefaultRead] at read
  rw [read]
  exact standalone_valid_header_fmm_P2bM_query_ALL_triple_native_lookup k cache valid key

end ReducibleFlow.Formal

