module
public import StandaloneValidHeaderLeafMemo
public import StandaloneValidHeaderBlockLoops

@[expose] public section

/-! The two ACTUAL nonrecursive @lru_cache(None) block functions, with
separate literal-key states and complete signed source-table/native
interfaces. Singleton and empty ordinary-root branches remain distinct. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderBlockMemo := StandaloneValidHeaderLeafMemo (List Nat)
abbrev StandaloneValidHeaderRootBlockMemo := StandaloneValidHeaderLeafMemo (Nat × List Nat)

def standaloneValidHeaderBlockSourceQuery (weights : List Nat) (memo : StandaloneValidHeaderBlockMemo) :
    FiniteWeightedTable Nat × StandaloneValidHeaderBlockMemo :=
  standaloneValidHeaderLeafQuery standaloneValidHeaderBlockRow weights memo

def standaloneValidHeaderRootBlockSourceQuery (root : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderRootBlockMemo) : FiniteWeightedTable Nat × StandaloneValidHeaderRootBlockMemo :=
  standaloneValidHeaderLeafQuery (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) (root, weights) memo

theorem standalone_valid_header_block_source_query_models (weights : List Nat) (memo : StandaloneValidHeaderBlockMemo)
    (models : StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow memo) :
    (standaloneValidHeaderBlockSourceQuery weights memo).fst = standaloneValidHeaderBlockRow weights ∧
      StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow (standaloneValidHeaderBlockSourceQuery weights memo).snd :=
  standalone_valid_header_leaf_query_models standaloneValidHeaderBlockRow weights memo models

theorem standalone_valid_header_root_block_source_query_models (root : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderRootBlockMemo)
    (models : StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) memo) :
    (standaloneValidHeaderRootBlockSourceQuery root weights memo).fst = standaloneValidHeaderRootBlockRow root weights ∧
      StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd)
        (standaloneValidHeaderRootBlockSourceQuery root weights memo).snd :=
  standalone_valid_header_leaf_query_models (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) (root, weights) memo models

theorem standalone_valid_header_block_source_cold_entire (weights : List Nat) :
    (standaloneValidHeaderBlockSourceQuery weights []).fst = standaloneValidHeaderBlockRow weights ∧
      StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow (standaloneValidHeaderBlockSourceQuery weights []).snd :=
  standalone_valid_header_block_source_query_models weights []
    (standalone_valid_header_leaf_memo_empty_models standaloneValidHeaderBlockRow)

theorem standalone_valid_header_root_block_source_cold_entire (root : Nat) (weights : List Nat) :
    (standaloneValidHeaderRootBlockSourceQuery root weights []).fst = standaloneValidHeaderRootBlockRow root weights ∧
      StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd)
        (standaloneValidHeaderRootBlockSourceQuery root weights []).snd :=
  standalone_valid_header_root_block_source_query_models root weights []
    (standalone_valid_header_leaf_memo_empty_models (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd))

theorem standalone_valid_header_block_source_every_key (weights : List Nat) (memo : StandaloneValidHeaderBlockMemo)
    (models : StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow memo) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderBlockSourceQuery weights memo).fst mass = listBlockMassKernel weights mass := by
  rw [(standalone_valid_header_block_source_query_models weights memo models).1]
  exact standalone_valid_header_block_row_actual_getter weights mass

theorem standalone_valid_header_root_block_source_every_key (root : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderRootBlockMemo)
    (models : StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) memo) (mass : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderRootBlockSourceQuery root weights memo).fst mass =
      listProtectedBlockMassKernel root weights mass := by
  rw [(standalone_valid_header_root_block_source_query_models root weights memo models).1]
  exact standalone_valid_header_root_block_row_actual_getter root weights mass

theorem standalone_valid_header_block_source_entire_mass_loop (weights : List Nat)
    (memo : StandaloneValidHeaderBlockMemo) (models : StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow memo)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderBlockSourceQuery weights memo).fst observe =
      ((List.finRange (weights.sum + 1)).map (fun mass => compactMassBlockKernel weights mass.val * observe mass.val)).sum := by
  rw [(standalone_valid_header_block_source_query_models weights memo models).1]
  exact standalone_valid_header_block_entire_mass_loop weights observe

theorem standalone_valid_header_root_block_source_entire_mass_loop (root : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderRootBlockMemo)
    (models : StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) memo)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderRootBlockSourceQuery root weights memo).fst observe =
      ((List.finRange (root + weights.sum + 1)).map (fun mass =>
        compactProtectedMassBlockKernel root weights mass.val * observe mass.val)).sum := by
  rw [(standalone_valid_header_root_block_source_query_models root weights memo models).1]
  exact standalone_valid_header_root_block_entire_mass_loop root weights observe

theorem standalone_valid_header_block_source_repeat (weights : List Nat) (memo : StandaloneValidHeaderBlockMemo) :
    standaloneValidHeaderBlockSourceQuery weights (standaloneValidHeaderBlockSourceQuery weights memo).snd =
      standaloneValidHeaderBlockSourceQuery weights memo :=
  standalone_valid_header_leaf_query_repeat standaloneValidHeaderBlockRow weights memo

theorem standalone_valid_header_root_block_source_repeat (root : Nat) (weights : List Nat) (memo : StandaloneValidHeaderRootBlockMemo) :
    standaloneValidHeaderRootBlockSourceQuery root weights (standaloneValidHeaderRootBlockSourceQuery root weights memo).snd =
      standaloneValidHeaderRootBlockSourceQuery root weights memo :=
  standalone_valid_header_leaf_query_repeat (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) (root, weights) memo

def standaloneValidHeaderBlockSourceRequests (keys : List (List Nat)) (memo : StandaloneValidHeaderBlockMemo) :
    List (FiniteWeightedTable Nat) × StandaloneValidHeaderBlockMemo :=
  standaloneValidHeaderLeafRequests standaloneValidHeaderBlockRow keys memo

def standaloneValidHeaderRootBlockSourceRequests (keys : List (Nat × List Nat)) (memo : StandaloneValidHeaderRootBlockMemo) :
    List (FiniteWeightedTable Nat) × StandaloneValidHeaderRootBlockMemo :=
  standaloneValidHeaderLeafRequests (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) keys memo

theorem standalone_valid_header_block_source_cold_history (keys : List (List Nat)) :
    (standaloneValidHeaderBlockSourceRequests keys []).fst = keys.map standaloneValidHeaderBlockRow ∧
      StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow (standaloneValidHeaderBlockSourceRequests keys []).snd :=
  standalone_valid_header_leaf_cold_requests standaloneValidHeaderBlockRow keys

theorem standalone_valid_header_root_block_source_cold_history (keys : List (Nat × List Nat)) :
    (standaloneValidHeaderRootBlockSourceRequests keys []).fst = keys.map (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) ∧
      StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd)
        (standaloneValidHeaderRootBlockSourceRequests keys []).snd :=
  standalone_valid_header_leaf_cold_requests (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) keys

theorem standalone_valid_header_block_source_history_lookup (keys : List (List Nat)) (key : List Nat)
    (member : key ∈ keys) : (standaloneValidHeaderBlockSourceRequests keys []).snd.lookup key = some (standaloneValidHeaderBlockRow key) :=
  standalone_valid_header_leaf_history_lookup standaloneValidHeaderBlockRow keys []
    (standalone_valid_header_leaf_memo_empty_models standaloneValidHeaderBlockRow) key member

theorem standalone_valid_header_root_block_source_history_lookup (keys : List (Nat × List Nat)) (key : Nat × List Nat)
    (member : key ∈ keys) : (standaloneValidHeaderRootBlockSourceRequests keys []).snd.lookup key =
      some (standaloneValidHeaderRootBlockRow key.fst key.snd) :=
  standalone_valid_header_leaf_history_lookup (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) keys []
    (standalone_valid_header_leaf_memo_empty_models (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd)) key member

theorem standalone_valid_header_block_source_singleton (mass : Nat) :
    (standaloneValidHeaderBlockSourceQuery [mass] []).fst = [(mass, 1)] := by
  rw [(standalone_valid_header_block_source_cold_entire [mass]).1, standalone_valid_header_block_singleton]

theorem standalone_valid_header_root_block_source_empty (root : Nat) :
    (standaloneValidHeaderRootBlockSourceQuery root [] []).fst = [(root, 1)] := by
  rw [(standalone_valid_header_root_block_source_cold_entire root []).1, standalone_valid_header_root_block_empty]

end ReducibleFlow.Formal

