module
public import FlatMarkedP2RootShooterCount

@[expose] public section

/-! Actual _fmm_conefacP2bM row chronology, including the forced source shot.
FULL physical cone coordinates remain separate from the source's reduced key:
tH=T-g, qH=Q-g. Conversion is proved lossless on actual literal graph keys. -/
namespace ReducibleFlow.Formal
open Classical

abbrev StandaloneValidHeaderFMMP2bMKey := Nat × Nat × Nat

def standaloneValidHeaderFMMP2bMShots (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : List Bool :=
  if key.2.2.2.2.2 then [true] else [false,true]

def standaloneValidHeaderFMMP2bMBase (m : Nat) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) : Nat :=
  2 ^ (m-key.2.1-key.2.2.2.2.1-1)

def standaloneValidHeaderFMMP2bMSourceKey (key : StandaloneValidHeaderFMMSingleSourceMarkedKey)
    (shot : Bool) : StandaloneValidHeaderFMMP2bMKey :=
  (key.1-bitValue key.2.2.2.1+bitValue shot,bitValue key.2.2.2.1,key.2.2.1)

def standaloneValidHeaderFMMP2bMFullKey (key : StandaloneValidHeaderFMMSingleSourceMarkedKey)
    (shot : Bool) : StandaloneValidHeaderFMMP2bMKey :=
  (key.1+bitValue shot,bitValue key.2.2.2.1,key.2.2.1+bitValue key.2.2.2.1)

def standaloneValidHeaderFMMP2bMItem (m : Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (entry : StandaloneValidHeaderFMMSingleSourceMarkedKey × Int) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  (standaloneValidHeaderFMMP2bMShots entry.1).foldl (fun out shot =>
    weightedTableInsert (standaloneValidHeaderFMMP2bMSourceKey entry.1 shot,
      entry.2 * (standaloneValidHeaderFMMP2bMBase m entry.1 : Int)) out) table

def standaloneValidHeaderFMMP2bMRows (m : Nat) (child : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  child.foldl (standaloneValidHeaderFMMP2bMItem m) table

public theorem sourceShotsObservation (shots : List Bool) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey)
    (weight : Int) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (shots.foldl (fun out shot =>
      weightedTableInsert (standaloneValidHeaderFMMP2bMSourceKey key shot,weight) out) table) observe =
      weightedTableObservation table observe + weight * (shots.map (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey key shot))).sum := by
  induction shots generalizing table with
  | nil => simp only [List.foldl_nil,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons shot rest ih =>
    rw [List.foldl_cons,ih,weighted_table_insert_observation]
    simp only [List.map_cons,List.sum_cons,Int.mul_add,Int.add_assoc]

theorem standalone_valid_header_fmm_P2bM_actual_rows_source_observation (m : Nat)
    (child : StandaloneValidHeaderFMMSingleSourceMarkedTable) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2bMRows m child table) observe =
      weightedTableObservation table observe + weightedTableObservation child (fun key =>
        (standaloneValidHeaderFMMP2bMBase m key : Int) *
          ((standaloneValidHeaderFMMP2bMShots key).map (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey key shot))).sum) := by
  induction child generalizing table with
  | nil => simp only [standaloneValidHeaderFMMP2bMRows,List.foldl_nil,weightedTableObservation,List.map_nil,List.sum_nil,Int.add_zero]
  | cons entry rest ih =>
    change weightedTableObservation (standaloneValidHeaderFMMP2bMRows m rest (standaloneValidHeaderFMMP2bMItem m table entry)) observe = _
    rw [ih]
    unfold standaloneValidHeaderFMMP2bMItem
    rw [sourceShotsObservation]
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_assoc,Int.add_assoc]

def standaloneValidHeaderFMMP2bMQuery {Other : Type} (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let child := standaloneValidHeaderFMMSMQuery m cache
  (standaloneValidHeaderFMMP2bMRows m child.1 [],child.2)

theorem standalone_valid_header_fmm_P2bM_actual_sm3_source_query_models {Other : Type}
    (m : Nat) (positive : 0 < m) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMP2bMQuery m cache).1 observe =
      standaloneValidHeaderFMMSingleSourceMarkedCountObservation m (fun key =>
        (standaloneValidHeaderFMMP2bMBase m key : Int) *
          ((standaloneValidHeaderFMMP2bMShots key).map (fun shot => observe (standaloneValidHeaderFMMP2bMSourceKey key shot))).sum) ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2bMQuery m cache).2 := by
  have child := standalone_valid_header_fmm_sm3_memo_query_models m positive cache valid
  refine ⟨?_,child.2⟩
  change weightedTableObservation (standaloneValidHeaderFMMP2bMRows m (standaloneValidHeaderFMMSMQuery m cache).1 []) observe = _
  rw [standalone_valid_header_fmm_P2bM_actual_rows_source_observation,child.1.2.1]
  simp only [weightedTableObservation,List.map_nil,List.sum_nil,Int.zero_add]

theorem standalone_valid_header_fmm_P2bM_FULL_reduced_coordinates_lossless
    (key : StandaloneValidHeaderFMMSingleSourceMarkedKey) (shot : Bool)
    (bounded : bitValue key.2.2.2.1 ≤ key.1) :
    standaloneValidHeaderFMMP2bMSourceKey key shot =
      ((standaloneValidHeaderFMMP2bMFullKey key shot).1-(standaloneValidHeaderFMMP2bMFullKey key shot).2.1,
        (standaloneValidHeaderFMMP2bMFullKey key shot).2.1,
        (standaloneValidHeaderFMMP2bMFullKey key shot).2.2-(standaloneValidHeaderFMMP2bMFullKey key shot).2.1) ∧
    standaloneValidHeaderFMMP2bMFullKey key shot =
      ((standaloneValidHeaderFMMP2bMSourceKey key shot).1+(standaloneValidHeaderFMMP2bMSourceKey key shot).2.1,
        (standaloneValidHeaderFMMP2bMSourceKey key shot).2.1,
        (standaloneValidHeaderFMMP2bMSourceKey key shot).2.2+(standaloneValidHeaderFMMP2bMSourceKey key shot).2.1) := by
  unfold standaloneValidHeaderFMMP2bMSourceKey standaloneValidHeaderFMMP2bMFullKey
  constructor
  · apply Prod.ext
    · dsimp only; omega
    · apply Prod.ext
      · rfl
      · dsimp only; omega
  · apply Prod.ext
    · dsimp only; omega
    · rfl

theorem standalone_valid_header_fmm_P2bM_actual_literal_graph_FULL_reduced_lossless
    {V : Type} (vertices : FiniteListing V) (r : V) (graph : FixedSourceMarkedSinkDAG V r) (shot : Bool) :
    let key := flatMarkedP2LiteralGraphKey vertices r graph
    standaloneValidHeaderFMMP2bMFullKey key shot =
      ((standaloneValidHeaderFMMP2bMSourceKey key shot).1+(standaloneValidHeaderFMMP2bMSourceKey key shot).2.1,
        (standaloneValidHeaderFMMP2bMSourceKey key shot).2.1,
        (standaloneValidHeaderFMMP2bMSourceKey key shot).2.2+(standaloneValidHeaderFMMP2bMSourceKey key shot).2.1) := by
  apply (standalone_valid_header_fmm_P2bM_FULL_reduced_coordinates_lossless
    (flatMarkedP2LiteralGraphKey vertices r graph) shot ?_).2
  change bitValue (decide (graph.val.val.val (.inl ()) (.inr r))) ≤
    selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val.val (.inl ()) v)
  by_cases edge : graph.val.val.val (.inl ()) (.inr r)
  · have positive := (selection_size_positive_iff_exists (sumListing unitListing vertices)
      (fun v => graph.val.val.val (.inl ()) v)).mpr ⟨.inr r,edge⟩
    simp only [bit_value_decide,ite_eq_left edge]
    omega
  · simp only [bit_value_decide,ite_eq_right edge,Nat.zero_le]

public theorem sourceShotsUnique (shots : List Bool) (key : StandaloneValidHeaderFMMSingleSourceMarkedKey)
    (weight : Int) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (unique : (table.map Prod.fst).Nodup) :
    ((shots.foldl (fun out shot => weightedTableInsert (standaloneValidHeaderFMMP2bMSourceKey key shot,weight) out) table).map Prod.fst).Nodup := by
  induction shots generalizing table with
  | nil => exact unique
  | cons shot rest ih =>
    have added := standalone_cfg_dictionary_write_unique
      (standaloneValidHeaderFMMP2bMSourceKey key shot,
        standaloneCfgDictionaryRead table (standaloneValidHeaderFMMP2bMSourceKey key shot)+weight) table unique
    rw [standalone_cfg_dictionary_assignment_as_increment] at added
    exact ih _ added

theorem standalone_valid_header_fmm_P2bM_actual_rows_unique (m : Nat)
    (child : StandaloneValidHeaderFMMSingleSourceMarkedTable) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMP2bMRows m child table).map Prod.fst).Nodup := by
  induction child generalizing table with
  | nil => exact unique
  | cons entry rest ih =>
    exact ih _ (sourceShotsUnique _ _ _ table unique)

theorem standalone_valid_header_fmm_P2bM_actual_query_foreign_lookup {Other : Type}
    (m : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMP2bMQuery m cache).2.lookup key = cache.lookup key :=
  standalone_valid_header_fmm_sm3_memo_foreign_lookup m cache key notD notM notSM

end ReducibleFlow.Formal

