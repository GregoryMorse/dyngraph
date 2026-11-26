module
public import FlatMarkedP2ForcedShooterCount

@[expose] public section

/-! Whole literal marked single-source DAG/shooter count equals actual P2 query.
Coefficient correspondence is for EVERY six-key value, with no key cutoff. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def flatMarkedP2LiteralGraphKey {V : Type} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) : StandaloneValidHeaderFMMSingleSourceMarkedKey :=
  (selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val.val (.inl ()) v),
    selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val.val),
    graphInDegree vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r,
    decide (graph.val.val.val (.inl ()) (.inr r)),
    graphMonopolyCount vertices (fun a b => graph.val.val.val (.inr a) (.inr b)) r,
    decide (OnlyOutputNeighbor graph.val.val.val (.inr r) (.inl ())))

public theorem p2LiteralGraphKeyIff {V : Type} (vertices : FiniteListing V) (r : V)
    (graph : FixedSourceMarkedSinkDAG V r) (d l e o : Nat) (hit only : Bool) :
    flatMarkedP2LiteralGraphKey vertices r graph = (d,l,e,hit,o,only) ↔
      markedSingleSourceKey vertices r d l e hit o only graph := by
  simp only [flatMarkedP2LiteralGraphKey, markedSingleSourceKey, Prod.mk.injEq]

noncomputable def flatMarkedP2LiteralGraphTable (k : Nat) : StandaloneValidHeaderFMMSingleSourceMarkedTable :=
  ((fixedSourceMarkedSinkDAGListing (optionListing (finListing k)) none).elements.map
    (fun graph => (flatMarkedP2LiteralGraphKey (optionListing (finListing k)) none graph, (1 : Int))))

theorem flat_marked_P2_literal_graph_table_ALL_six_key_lookup
    (k d l e o : Nat) (hit only : Bool) :
    weightedTableLookup (flatMarkedP2LiteralGraphTable k) (d,l,e,hit,o,only) =
      (MarkedSingleSourceNumber (k + 2) d l e hit o only : Int) := by
  unfold weightedTableLookup weightedTableObservation flatMarkedP2LiteralGraphTable
  simp only [List.map_map, Function.comp_def, Int.one_mul]
  simp only [p2LiteralGraphKeyIff]
  rw [finite_listing_indicator_count_integer]
  rfl

public theorem p2ConstantIntSum {A : Type} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Int.natCast_zero, Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one, ih, Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _

noncomputable def flatMarkedP2WholeShooterListing (k : Nat) :=
  sigmaListing (fixedSourceMarkedSinkDAGListing (optionListing (finListing k)) none)
    (fun graph => flatMarkedP2ShooterListing (optionListing (finListing k)) none graph)

theorem standalone_valid_header_fmm_P2_query_WHOLE_literal_graph_shooter_count {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2Query (k + 2) cache).1 observe =
      ((flatMarkedP2WholeShooterListing k).elements.map (fun code =>
        observe (graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none)))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2Query (k + 2) cache).2 := by
  let vertices := optionListing (finListing k)
  let graphs := fixedSourceMarkedSinkDAGListing vertices none
  let shooters := fun graph : FixedSourceMarkedSinkDAG (Option (Fin k)) none => flatMarkedP2ShooterListing vertices none graph
  let value := fun key => (standaloneValidHeaderFMMP2Weight (k + 2) key : Int) * observe (key.2.2.1 + bitValue key.2.2.2.1)
  have child := standalone_valid_header_fmm_sm3_memo_query_models (k + 2) (by omega) cache valid
  have same : ∀ key, weightedTableLookup (standaloneValidHeaderFMMSMQuery (k + 2) cache).1 key =
      weightedTableLookup (flatMarkedP2LiteralGraphTable k) key := by
    rintro ⟨d,l,e,hit,o,only⟩
    rw [← standalone_cfg_dictionary_read_whole_lookup _ child.1.1,
      standalone_valid_header_fmm_sm3_memo_ALL_default_zero_literal_getters _ (by omega) cache valid,
      flat_marked_P2_literal_graph_table_ALL_six_key_lookup]
  have table := weighted_table_lookup_observation_ext _ _ same value
  have native := standalone_valid_header_fmm_P2_rows_literal_observation (k + 2)
    (standaloneValidHeaderFMMSMQuery (k + 2) cache).1 [] observe
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add] at native
  have all := weighted_sigma_sum_integer graphs shooters (fun code =>
    observe (graphInDegree (sumListing unitListing vertices) code.1.val.val.val (.inr none)))
  have inner : (graphs.elements.map (fun graph =>
      ((shooters graph).elements.map (fun _ => observe (graphInDegree (sumListing unitListing vertices) graph.val.val.val (.inr none)))).sum)).sum =
      weightedTableObservation (flatMarkedP2LiteralGraphTable k) value := by
    unfold weightedTableObservation flatMarkedP2LiteralGraphTable
    simp only [List.map_map, Function.comp_def, Int.one_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    rw [p2ConstantIntSum, ← cardinality_from_listing ⟨shooters graph⟩ (shooters graph), flat_marked_P2_forced_shooter_literal_count]
    have size : (sumListing unitListing vertices).elements.length = k + 2 := by
      simp only [vertices, sumListing, unitListing, List.length_append, List.length_map, List.length_cons, List.length_nil,
        option_listing_size, fin_listing_length]
      omega
    change _ = (standaloneValidHeaderFMMP2Weight (k + 2) (flatMarkedP2LiteralGraphKey vertices none graph) : Int) *
      observe ((flatMarkedP2LiteralGraphKey vertices none graph).2.2.1 + bitValue (flatMarkedP2LiteralGraphKey vertices none graph).2.2.2.1)
    rw [flat_marked_P2_return_FULL_indegree, size]
    unfold standaloneValidHeaderFMMP2Weight flatMarkedP2LiteralGraphKey
    by_cases only : OnlyOutputNeighbor graph.val.val.val (.inr none) (.inl ()) <;> simp [only]
  refine ⟨?_, child.2⟩
  exact native.trans (table.trans (inner.symm.trans all.symm))

theorem standalone_valid_header_fmm_P2_rows_unique (m : Nat)
    (child : StandaloneValidHeaderFMMSingleSourceMarkedTable) (table : FiniteWeightedTable Nat)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMP2Rows m child table).map Prod.fst).Nodup := by
  induction child generalizing table with
  | nil => exact unique
  | cons entry rest ih =>
    have added := standalone_cfg_dictionary_write_unique
      (entry.1.2.2.1 + bitValue entry.1.2.2.2.1,
        standaloneCfgDictionaryRead table (entry.1.2.2.1 + bitValue entry.1.2.2.2.1) +
          entry.2 * (standaloneValidHeaderFMMP2Weight m entry.1 : Int)) table unique
    rw [standalone_cfg_dictionary_assignment_as_increment] at added
    exact ih _ added

theorem standalone_valid_header_fmm_P2_query_ALL_literal_q_lookup {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (q : Nat) : weightedTableLookup (standaloneValidHeaderFMMP2Query (k + 2) cache).1 q =
      (finiteCardinality ⟨subtypeListing (flatMarkedP2WholeShooterListing k) (fun code =>
        graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none) = q)⟩ : Int) := by
  have whole := (standalone_valid_header_fmm_P2_query_WHOLE_literal_graph_shooter_count k cache valid
    (fun key => if key = q then 1 else 0)).1
  exact whole.trans (finite_listing_indicator_count_integer _ _)

theorem standalone_valid_header_fmm_P2_query_ALL_literal_q_default_dictionary {Other : Type}
    (k : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (q : Nat) : standaloneCfgDictionaryRead (standaloneValidHeaderFMMP2Query (k + 2) cache).1 q =
      (finiteCardinality ⟨subtypeListing (flatMarkedP2WholeShooterListing k) (fun code =>
        graphInDegree (sumListing unitListing (optionListing (finListing k))) code.1.val.val.val (.inr none) = q)⟩ : Int) := by
  have unique : (((standaloneValidHeaderFMMP2Query (k + 2) cache).1).map Prod.fst).Nodup :=
    standalone_valid_header_fmm_P2_rows_unique _ _ [] List.nodup_nil
  rw [standalone_cfg_dictionary_read_whole_lookup _ unique]
  exact standalone_valid_header_fmm_P2_query_ALL_literal_q_lookup k cache valid q

end ReducibleFlow.Formal

