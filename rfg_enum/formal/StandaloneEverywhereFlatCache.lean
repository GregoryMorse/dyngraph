module
public import StandaloneEverywhereBellMemo

@[expose] public section

/-! The actual persistent F dictionary and fresh-on-miss lexical B cache.
Every recursive Flat call has a strictly smaller positive index. The
terminating evaluator starts from the source's empty F/W/None state. Its
zero query is 0; the positive queries are the original Flat counts. -/
namespace ReducibleFlow.Formal

abbrev StandaloneEverywhereFlatState := List (Nat × Int) × StandaloneEverywhereAssemblyState

noncomputable def standaloneEverywhereFlatExpected (n : Nat) : Int :=
  if n = 0 then 0 else flatGraphSeries n

def StandaloneEverywhereFlatModels (state : StandaloneEverywhereFlatState) : Prop :=
  (state.1.map Prod.fst).Nodup ∧
    (∀ pair ∈ state.1, pair.2 = standaloneEverywhereFlatExpected pair.1) ∧
    StandaloneEverywhereAssemblyModels state.2

def standaloneEverywhereFlatStore (n : Nat) (value : Int) (state : StandaloneEverywhereFlatState) :
    StandaloneEverywhereFlatState :=
  ((n, value) :: state.1.filter (fun pair => pair.1 != n), state.2)

theorem standalone_everywhere_flat_empty_models : StandaloneEverywhereFlatModels ([], [], none) :=
  ⟨List.nodup_nil, (fun pair member => by cases member), standalone_everywhere_assembly_empty_models⟩

theorem standalone_everywhere_flat_store_models (n : Nat) (value : Int)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state)
    (correct : value = standaloneEverywhereFlatExpected n) :
    StandaloneEverywhereFlatModels (standaloneEverywhereFlatStore n value state) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨pair, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) model.1
  · constructor
    · intro pair member
      rcases List.mem_cons.mp member with same | old
      · subst pair
        exact correct
      · exact model.2.1 pair (List.mem_filter.mp old).1
    · exact model.2.2

def standaloneEverywhereFlatAssemblyQuery (j : Nat) (state : StandaloneEverywhereFlatState) :
    Nat × StandaloneEverywhereFlatState :=
  let result := standaloneEverywhereAssemblyQuery j state.2
  (result.1, state.1, result.2)

theorem standalone_everywhere_flat_assembly_query_models (j : Nat)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereFlatAssemblyQuery j state).1 = FocusTopNumber j ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereFlatAssemblyQuery j state).2 := by
  have result := standalone_everywhere_assembly_query_models j state.2 model.2.2
  exact ⟨result.1, model.1, model.2.1, result.2⟩

def standaloneEverywhereFlatTerms
    (query : Nat → StandaloneEverywhereFlatState → Int × StandaloneEverywhereFlatState)
    (n : Nat) : List Nat → StandaloneEverywhereBellMemo → StandaloneEverywhereFlatState →
      Int × StandaloneEverywhereBellMemo × StandaloneEverywhereFlatState
  | [], memo, state => (0, memo, state)
  | i :: indices, memo, state =>
    let block := standaloneEverywhereBellQuery query n (i + 1) memo state
    let forest := standaloneEverywhereFlatAssemblyQuery (i + 1) block.2.2
    let later := standaloneEverywhereFlatTerms query n indices block.2.1 forest.2
    (block.1 * forest.1 + later.1, later.2.1, later.2.2)

theorem standalone_everywhere_flat_terms_models (n : Nat)
    (query : Nat → StandaloneEverywhereFlatState → Int × StandaloneEverywhereFlatState)
    (callback : StandaloneEverywhereFlatCallback n query StandaloneEverywhereFlatModels)
    (indices : List Nat) (memo : StandaloneEverywhereBellMemo)
    (memoCorrect : StandaloneEverywhereBellModels memo)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereFlatTerms query n indices memo state).1 =
        (indices.map (fun i => integerBellTable (oeisFlatPointedContent flatGraphSeries) n (i + 1) *
          (FocusTopNumber (i + 1) : Int))).sum ∧
      StandaloneEverywhereBellModels (standaloneEverywhereFlatTerms query n indices memo state).2.1 ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereFlatTerms query n indices memo state).2.2 := by
  induction indices generalizing memo state with
  | nil => exact ⟨rfl, memoCorrect, model⟩
  | cons i indices ih =>
    have block := standalone_everywhere_bell_query_models n n (i + 1) query
      StandaloneEverywhereFlatModels callback (Nat.le_refl n) memo memoCorrect state model
    have forest := standalone_everywhere_flat_assembly_query_models (i + 1)
      (standaloneEverywhereBellQuery query n (i + 1) memo state).2.2 block.2.2
    have later := ih (standaloneEverywhereBellQuery query n (i + 1) memo state).2.1 block.2.1
      (standaloneEverywhereFlatAssemblyQuery (i + 1)
        (standaloneEverywhereBellQuery query n (i + 1) memo state).2.2).2 forest.2
    constructor
    · change (standaloneEverywhereBellQuery query n (i + 1) memo state).1 *
          (standaloneEverywhereFlatAssemblyQuery (i + 1) _).1 +
          (standaloneEverywhereFlatTerms query n indices _ _).1 = _
      rw [block.1, forest.1, later.1]
      rfl
    · exact later.2

theorem standalone_everywhere_flat_pointed_prefix (n k : Nat) (bounded : k ≤ n + 1) :
    oeisFlatPointedContent flatGraphSeries k =
      oeisFlatPointedContent (completeSeriesPrefix (fun i : Fin (n + 1) => flatGraphSeries i.val)) k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      change (k + 2 : Nat) * (2 * flatGraphSeries (k + 1)) =
        (k + 2 : Nat) * (2 * completeSeriesPrefix _ (k + 1))
      unfold completeSeriesPrefix
      rw [dite_eq_left (show k + 1 < n + 1 by omega)]

theorem standalone_everywhere_flat_source_sum (n : Nat) :
    ((List.range n).map (fun i => integerBellTable (oeisFlatPointedContent flatGraphSeries) n (i + 1) *
      (FocusTopNumber (i + 1) : Int))).sum = standaloneEverywhereFlatExpected n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [standalone_everywhere_bell_range_fin_sum]
    unfold standaloneEverywhereFlatExpected
    rw [ite_eq_right (show n + 1 ≠ 0 by omega), oeis_flat_source_production_rule (n + 1),
      oeis_flat_production_positive_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [integer_bell_table_prefix (n + 1) (i.val + 1) _ _
      (standalone_everywhere_flat_pointed_prefix n)]
    rw [oeis_flat_assembly_native_model]
    rfl

def standaloneEverywhereFlatQuery : Nat → Nat → StandaloneEverywhereFlatState →
    Int × StandaloneEverywhereFlatState
  | 0, n, state => (state.1.lookup n |>.getD 0, state)
  | fuel + 1, n, state =>
    match state.1.lookup n with
    | some value => (value, state)
    | none =>
      let terms := standaloneEverywhereFlatTerms (standaloneEverywhereFlatQuery fuel) n
        (List.range n) [] state
      (terms.1, standaloneEverywhereFlatStore n terms.1 terms.2.2)

theorem standalone_everywhere_flat_cache_hit (fuel n : Nat)
    (state : StandaloneEverywhereFlatState) (value : Int) (found : state.1.lookup n = some value) :
    standaloneEverywhereFlatQuery fuel n state = (value, state) := by
  cases fuel <;> simp only [standaloneEverywhereFlatQuery, found, Option.getD_some]

theorem standalone_everywhere_flat_store_getter (n : Nat) (value : Int)
    (state : StandaloneEverywhereFlatState) :
    (standaloneEverywhereFlatStore n value state).1.lookup n = some value :=
  List.lookup_cons_self

theorem standalone_everywhere_flat_query_models (fuel n : Nat) (enough : n < fuel)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereFlatQuery fuel n state).1 = standaloneEverywhereFlatExpected n ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereFlatQuery fuel n state).2 := by
  induction fuel generalizing n state with
  | zero => omega
  | succ fuel ih =>
    cases found : state.1.lookup n with
    | some value =>
      simp only [standaloneEverywhereFlatQuery, found]
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have correct := model.2.1 (n, value) (by rw [equation]; simp)
      exact ⟨correct, model⟩
    | none =>
      have callback : StandaloneEverywhereFlatCallback n (standaloneEverywhereFlatQuery fuel)
          StandaloneEverywhereFlatModels := by
        intro k positive smaller current valid
        have result := ih k (by omega) current valid
        rw [standaloneEverywhereFlatExpected, ite_eq_right (show k ≠ 0 by omega)] at result
        exact result
      have terms := standalone_everywhere_flat_terms_models n (standaloneEverywhereFlatQuery fuel)
        callback (List.range n) [] standalone_everywhere_bell_empty_models state model
      have correct := terms.1.trans (standalone_everywhere_flat_source_sum n)
      simp only [standaloneEverywhereFlatQuery, found]
      exact ⟨correct, standalone_everywhere_flat_store_models n _ _ terms.2.2 correct⟩

def standaloneEverywhereFlatSourceQuery (n : Nat) (state : StandaloneEverywhereFlatState) :
    Int × StandaloneEverywhereFlatState := standaloneEverywhereFlatQuery (n + 1) n state

theorem standalone_everywhere_flat_source_query_models (n : Nat)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereFlatSourceQuery n state).1 = standaloneEverywhereFlatExpected n ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereFlatSourceQuery n state).2 :=
  standalone_everywhere_flat_query_models (n + 1) n (by omega) state model

def standaloneEverywhereFlatSourceRun : List Nat → StandaloneEverywhereFlatState →
    List Int × StandaloneEverywhereFlatState
  | [], state => ([], state)
  | n :: queries, state =>
    let first := standaloneEverywhereFlatSourceQuery n state
    let later := standaloneEverywhereFlatSourceRun queries first.2
    (first.1 :: later.1, later.2)

theorem standalone_everywhere_flat_source_run_models (queries : List Nat)
    (state : StandaloneEverywhereFlatState) (model : StandaloneEverywhereFlatModels state) :
    (standaloneEverywhereFlatSourceRun queries state).1 = queries.map standaloneEverywhereFlatExpected ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereFlatSourceRun queries state).2 := by
  induction queries generalizing state with
  | nil => exact ⟨rfl, model⟩
  | cons n queries ih =>
    have first := standalone_everywhere_flat_source_query_models n state model
    have later := ih (standaloneEverywhereFlatSourceQuery n state).2 first.2
    constructor
    · change (standaloneEverywhereFlatSourceQuery n state).1 ::
          (standaloneEverywhereFlatSourceRun queries (standaloneEverywhereFlatSourceQuery n state).2).1 =
          standaloneEverywhereFlatExpected n :: queries.map standaloneEverywhereFlatExpected
      rw [first.1, later.1]
    · exact later.2

theorem standalone_everywhere_flat_source_queries (queries : List Nat) :
    (standaloneEverywhereFlatSourceRun queries ([], [], none)).1 =
        queries.map standaloneEverywhereFlatExpected ∧
      StandaloneEverywhereFlatModels (standaloneEverywhereFlatSourceRun queries ([], [], none)).2 :=
  standalone_everywhere_flat_source_run_models queries ([], [], none) standalone_everywhere_flat_empty_models

theorem standalone_everywhere_flat_source_zero :
    (standaloneEverywhereFlatSourceQuery 0 ([], [], none)).1 = 0 :=
  (standalone_everywhere_flat_source_query_models 0 ([], [], none) standalone_everywhere_flat_empty_models).1

theorem standalone_everywhere_flat_source_positive_export (n : Nat) (positive : 0 < n) :
    (standaloneEverywhereFlatSourceQuery n ([], [], none)).1.toNat = A400560EntryNumber n := by
  have result := (standalone_everywhere_flat_source_query_models n ([], [], none)
    standalone_everywhere_flat_empty_models).1
  rw [standaloneEverywhereFlatExpected, ite_eq_right (show n ≠ 0 by omega)] at result
  rw [result]
  change (FlatNumber n : Int).toNat = A400560EntryNumber n
  rw [Int.toNat_natCast, a400560_literal_count]

theorem standalone_everywhere_flat_source_positive_native (n : Nat) (positive : 0 < n) :
    (standaloneEverywhereFlatSourceQuery n ([], [], none)).1.toNat = A400560Native n :=
  (standalone_everywhere_flat_source_positive_export n positive).trans (a400560_native_export n).symm

end ReducibleFlow.Formal

