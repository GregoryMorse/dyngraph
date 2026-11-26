module
public import StandaloneEverywhereAssemblyCache

@[expose] public section

/-! The actual lexical B dictionary in count_flat_all_valid. A cache miss
evaluates g before the smaller B call, in the written size order, and then
writes the computed cell. The callback contract only uses positive Flat
indices strictly below the enclosing F query. -/
namespace ReducibleFlow.Formal

abbrev StandaloneEverywhereBellMemo := List ((Nat × Nat) × Int)

def StandaloneEverywhereBellModels (memo : StandaloneEverywhereBellMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ pair ∈ memo,
    pair.2 = integerBellTable (oeisFlatPointedContent flatGraphSeries) pair.1.1 pair.1.2

def standaloneEverywhereBellStore (nn j : Nat) (value : Int)
    (memo : StandaloneEverywhereBellMemo) : StandaloneEverywhereBellMemo :=
  ((nn, j), value) :: memo.filter (fun pair => pair.1 != (nn, j))

theorem standalone_everywhere_bell_empty_models : StandaloneEverywhereBellModels [] := by
  exact ⟨List.nodup_nil, fun pair member => by cases member⟩

theorem standalone_everywhere_bell_store_models (nn j : Nat) (value : Int)
    (memo : StandaloneEverywhereBellMemo) (model : StandaloneEverywhereBellModels memo)
    (correct : value = integerBellTable (oeisFlatPointedContent flatGraphSeries) nn j) :
    StandaloneEverywhereBellModels (standaloneEverywhereBellStore nn j value memo) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨pair, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) model.1
  · intro pair member
    rcases List.mem_cons.mp member with same | old
    · subst pair
      exact correct
    · exact model.2 pair (List.mem_filter.mp old).1

theorem standalone_everywhere_bell_store_getter (nn j : Nat) (value : Int)
    (memo : StandaloneEverywhereBellMemo) :
    (standaloneEverywhereBellStore nn j value memo).lookup (nn, j) = some value := by
  exact List.lookup_cons_self

def standaloneEverywhereConeQuery {State : Type} (query : Nat → State → Int × State)
    (size : Nat) (state : State) : Int × State :=
  if size = 1 then (1, state) else
    let child := query (size - 1) state
    (2 * child.1, child.2)

def StandaloneEverywhereFlatCallback {State : Type} (bound : Nat)
    (query : Nat → State → Int × State) (model : State → Prop) : Prop :=
  ∀ k, 0 < k → k < bound → ∀ state, model state →
    (query k state).1 = flatGraphSeries k ∧ model (query k state).2

theorem standalone_everywhere_cone_query_models {State : Type} (bound nn i : Nat)
    (query : Nat → State → Int × State) (model : State → Prop)
    (callback : StandaloneEverywhereFlatCallback bound query model)
    (state : State) (valid : model state) (sizeBound : i + 1 ≤ nn) (frame : nn ≤ bound) :
    (i + 1 : Nat) * (standaloneEverywhereConeQuery query (i + 1) state).1 =
        oeisFlatPointedContent flatGraphSeries (i + 1) ∧
      model (standaloneEverywhereConeQuery query (i + 1) state).2 := by
  cases i with
  | zero => exact ⟨rfl, valid⟩
  | succ i =>
    have child := callback (i + 1) (by omega) (by omega) state valid
    simp only [standaloneEverywhereConeQuery, show ¬ i + 1 + 1 = 1 by omega,
      ite_false, show i + 1 + 1 - 1 = i + 1 by omega]
    change (i + 2 : Nat) * (2 * (query (i + 1) state).1) =
      (i + 2 : Nat) * (2 * flatGraphSeries (i + 1)) ∧ model (query (i + 1) state).2
    exact ⟨congrArg (fun value : Int => (i + 2 : Nat) * (2 * value)) child.1, child.2⟩

def standaloneEverywhereBellTerms {State : Type}
    (query : Nat → State → Int × State)
    (child : Nat → StandaloneEverywhereBellMemo → State → Int × StandaloneEverywhereBellMemo × State)
    (nn : Nat) : List Nat → StandaloneEverywhereBellMemo → State →
      Int × StandaloneEverywhereBellMemo × State
  | [], memo, state => (0, memo, state)
  | i :: indices, memo, state =>
    let cone := standaloneEverywhereConeQuery query (i + 1) state
    let block := child (nn - (i + 1)) memo cone.2
    let later := standaloneEverywhereBellTerms query child nn indices block.2.1 block.2.2
    ((Binomial (nn - 1) i : Int) * (i + 1 : Nat) * cone.1 * block.1 + later.1,
      later.2.1, later.2.2)

def standaloneEverywhereBellQuery {State : Type} (query : Nat → State → Int × State) :
    Nat → Nat → StandaloneEverywhereBellMemo → State → Int × StandaloneEverywhereBellMemo × State
  | nn, 0, memo, state =>
    match memo.lookup (nn, 0) with
    | some value => (value, memo, state)
    | none =>
      let value := if nn = 0 then 1 else 0
      (value, standaloneEverywhereBellStore nn 0 value memo, state)
  | nn, j + 1, memo, state =>
    match memo.lookup (nn, j + 1) with
    | some value => (value, memo, state)
    | none =>
      let terms := standaloneEverywhereBellTerms query
        (fun m cache current => standaloneEverywhereBellQuery query m j cache current)
        nn (List.range (nn - j)) memo state
      (terms.1, standaloneEverywhereBellStore nn (j + 1) terms.1 terms.2.1, terms.2.2)

theorem standalone_everywhere_bell_cache_hit {State : Type} (nn j : Nat)
    (query : Nat → State → Int × State) (memo : StandaloneEverywhereBellMemo)
    (state : State) (value : Int) (found : memo.lookup (nn, j) = some value) :
    standaloneEverywhereBellQuery query nn j memo state = (value, memo, state) := by
  cases j <;> simp only [standaloneEverywhereBellQuery, found]

theorem standalone_everywhere_bell_terms_models {State : Type} (bound nn j : Nat)
    (query : Nat → State → Int × State) (model : State → Prop)
    (callback : StandaloneEverywhereFlatCallback bound query model)
    (child : Nat → StandaloneEverywhereBellMemo → State → Int × StandaloneEverywhereBellMemo × State)
    (childCorrect : ∀ m, m ≤ bound → ∀ cache current,
      StandaloneEverywhereBellModels cache → model current →
      (child m cache current).1 = integerBellTable (oeisFlatPointedContent flatGraphSeries) m j ∧
        StandaloneEverywhereBellModels (child m cache current).2.1 ∧ model (child m cache current).2.2)
    (indices : List Nat) (sizes : ∀ i ∈ indices, i + 1 ≤ nn) (frame : nn ≤ bound)
    (memo : StandaloneEverywhereBellMemo) (memoCorrect : StandaloneEverywhereBellModels memo)
    (state : State) (valid : model state) :
    (standaloneEverywhereBellTerms query child nn indices memo state).1 =
        (indices.map (fun i => (Binomial (nn - 1) i : Int) *
          oeisFlatPointedContent flatGraphSeries (i + 1) *
          integerBellTable (oeisFlatPointedContent flatGraphSeries) (nn - (i + 1)) j)).sum ∧
      StandaloneEverywhereBellModels (standaloneEverywhereBellTerms query child nn indices memo state).2.1 ∧
      model (standaloneEverywhereBellTerms query child nn indices memo state).2.2 := by
  induction indices generalizing memo state with
  | nil => exact ⟨rfl, memoCorrect, valid⟩
  | cons i indices ih =>
    have cone := standalone_everywhere_cone_query_models bound nn i query model callback state valid
      (sizes i (by simp)) frame
    have block := childCorrect (nn - (i + 1)) (by omega) memo
      (standaloneEverywhereConeQuery query (i + 1) state).2 memoCorrect cone.2
    have later := ih (fun k member => sizes k (by simp [member]))
      (child (nn - (i + 1)) memo (standaloneEverywhereConeQuery query (i + 1) state).2).2.1 block.2.1
      (child (nn - (i + 1)) memo (standaloneEverywhereConeQuery query (i + 1) state).2).2.2 block.2.2
    constructor
    · change (Binomial (nn - 1) i : Int) * (i + 1 : Nat) *
          (standaloneEverywhereConeQuery query (i + 1) state).1 * (child _ _ _).1 +
          (standaloneEverywhereBellTerms query child nn indices _ _).1 = _
      rw [Int.mul_assoc (Binomial (nn - 1) i : Int), cone.1, block.1, later.1]
      rfl
    · exact later.2

theorem standalone_everywhere_bell_range_fin_sum (bound : Nat) (term : Nat → Int) :
    ((List.range bound).map term).sum = ((List.finRange bound).map (fun i => term i.val)).sum := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
    rw [List.range_succ, List.finRange_succ_last]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      Fin.val_castSucc, Fin.val_last, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Int.add_zero, ih]

theorem standalone_everywhere_bell_source_range (nn j : Nat) :
    ((List.range (nn - j)).map (fun i => (Binomial (nn - 1) i : Int) *
      oeisFlatPointedContent flatGraphSeries (i + 1) *
      integerBellTable (oeisFlatPointedContent flatGraphSeries) (nn - (i + 1)) j)).sum =
      integerBellTable (oeisFlatPointedContent flatGraphSeries) nn (j + 1) := by
  cases nn with
  | zero => simp only [Nat.zero_sub, List.range_zero, List.map_nil, List.sum_nil, integerBellTable]
  | succ n =>
    by_cases bounded : j ≤ n
    · rw [show n + 1 - j = n - j + 1 by omega, show n + 1 - 1 = n by omega,
        standalone_everywhere_bell_range_fin_sum,
        oeis_flat_production_block_truncated _ n j bounded]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [show n + 1 - (i.val + 1) = n - i.val by omega]
    · rw [show n + 1 - j = 0 by omega, List.range_zero, List.map_nil, List.sum_nil,
        integer_bell_above_size _ (n + 1) (j + 1) (by omega)]

theorem standalone_everywhere_bell_query_models {State : Type} (bound nn j : Nat)
    (query : Nat → State → Int × State) (model : State → Prop)
    (callback : StandaloneEverywhereFlatCallback bound query model) (frame : nn ≤ bound)
    (memo : StandaloneEverywhereBellMemo) (memoCorrect : StandaloneEverywhereBellModels memo)
    (state : State) (valid : model state) :
    (standaloneEverywhereBellQuery query nn j memo state).1 =
        integerBellTable (oeisFlatPointedContent flatGraphSeries) nn j ∧
      StandaloneEverywhereBellModels (standaloneEverywhereBellQuery query nn j memo state).2.1 ∧
      model (standaloneEverywhereBellQuery query nn j memo state).2.2 := by
  induction j generalizing nn memo state with
  | zero =>
    cases found : memo.lookup (nn, 0) with
    | some value =>
      simp only [standaloneEverywhereBellQuery, found]
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have correct := memoCorrect.2 ((nn, 0), value) (by rw [equation]; simp)
      exact ⟨correct, memoCorrect, valid⟩
    | none =>
      have correct : (if nn = 0 then 1 else 0) =
          integerBellTable (oeisFlatPointedContent flatGraphSeries) nn 0 := by
        cases nn <;> simp only [integerBellTable, Nat.succ_ne_zero, ite_true, ite_false]
      simp only [standaloneEverywhereBellQuery, found]
      exact ⟨correct, standalone_everywhere_bell_store_models nn 0 _ memo memoCorrect correct, valid⟩
  | succ j ih =>
    cases found : memo.lookup (nn, j + 1) with
    | some value =>
      simp only [standaloneEverywhereBellQuery, found]
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have correct := memoCorrect.2 ((nn, j + 1), value) (by rw [equation]; simp)
      exact ⟨correct, memoCorrect, valid⟩
    | none =>
      have terms := standalone_everywhere_bell_terms_models bound nn j query model callback
        (fun m cache current => standaloneEverywhereBellQuery query m j cache current)
        (fun m small cache current cacheValid currentValid => ih m small cache cacheValid current currentValid)
        (List.range (nn - j)) (fun i member => by have small := List.mem_range.mp member; omega)
        frame memo memoCorrect state valid
      have correct := terms.1.trans (standalone_everywhere_bell_source_range nn j)
      simp only [standaloneEverywhereBellQuery, found]
      exact ⟨correct, standalone_everywhere_bell_store_models nn (j + 1) _ _ terms.2.1 correct, terms.2.2⟩

theorem standalone_everywhere_bell_fresh_query {State : Type} (bound nn j : Nat)
    (query : Nat → State → Int × State) (model : State → Prop)
    (callback : StandaloneEverywhereFlatCallback bound query model) (frame : nn ≤ bound)
    (state : State) (valid : model state) :
    (standaloneEverywhereBellQuery query nn j [] state).1 =
        integerBellTable (oeisFlatPointedContent flatGraphSeries) nn j ∧
      StandaloneEverywhereBellModels (standaloneEverywhereBellQuery query nn j [] state).2.1 ∧
      model (standaloneEverywhereBellQuery query nn j [] state).2.2 :=
  standalone_everywhere_bell_query_models bound nn j query model callback frame []
    standalone_everywhere_bell_empty_models state valid

end ReducibleFlow.Formal

