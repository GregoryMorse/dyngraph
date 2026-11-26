module
public import StandaloneValidHeaderSomeMemoState

@[expose] public section

/-! The actual scalar assembly order with a recursively cached child call
before each +=, and its changed cache threaded into the next source row. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderSomeMemoQuery := List Nat → StandaloneValidHeaderSomeMemo →
  Option Int × StandaloneValidHeaderSomeMemo

def StandaloneValidHeaderSomeMemoCallback (bound : Nat) (query : StandaloneValidHeaderSomeMemoQuery) : Prop :=
  ∀ word, word.length < bound → 0 < word.length → sortedMassList word = word →
    ∀ memo, StandaloneValidHeaderSomeMemoModels memo →
      (query word memo).fst = some (listHeaderMass word : Int) ∧ StandaloneValidHeaderSomeMemoModels (query word memo).snd

def standaloneValidHeaderSomeMemoRows (query : StandaloneValidHeaderSomeMemoQuery) (weights : List Nat) :
    FiniteWeightedTable (List Nat) → Int → StandaloneValidHeaderSomeMemo →
    Option Int × StandaloneValidHeaderSomeMemo
  | [], total, memo => (some total, memo)
  | entry :: rows, total, memo =>
    if entry.fst.length = weights.length then
      if entry.fst = weights ∧ entry.snd = 1 then
        standaloneValidHeaderSomeMemoRows query weights rows total memo
      else (none, memo)
    else
      let child := query entry.fst memo
      match child.fst with
      | none => (none, child.snd)
      | some value => standaloneValidHeaderSomeMemoRows query weights rows
          (total + standaloneValidHeaderSomeSign (weights.length - entry.fst.length) * entry.snd * value) child.snd

theorem standalone_valid_header_some_memo_rows_models (query : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (callback : StandaloneValidHeaderSomeMemoCallback weights.length query)
    (rows : FiniteWeightedTable (List Nat))
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderAssemblies weights)
    (total : Int) (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo) :
    (standaloneValidHeaderSomeMemoRows query weights rows total memo).fst =
      some (standaloneValidHeaderSomeRows weights (fun word => (listHeaderMass word : Int)) rows total) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeMemoRows query weights rows total memo).snd := by
  induction rows generalizing total memo with
  | nil => exact ⟨rfl, models⟩
  | cons entry rows ih =>
    have member := support entry (List.mem_cons_self)
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderAssemblies weights :=
      fun row inside => support row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.length = weights.length
    · have assertion := standalone_valid_header_some_full_size_assertion weights ordered entry member full
      rw [standaloneValidHeaderSomeMemoRows, ite_eq_left full, ite_eq_left assertion,
        standaloneValidHeaderSomeRows, ite_eq_left full]
      exact ih tailSupport total memo models
    · have child := callback entry.fst
        (standalone_valid_header_some_proper_child_strict weights entry member full)
        (standalone_valid_header_some_child_nonempty weights nonempty entry member)
        (standalone_valid_header_some_child_sorted weights entry member) memo models
      rw [standaloneValidHeaderSomeMemoRows, ite_eq_right full]
      dsimp only
      rw [child.1, standaloneValidHeaderSomeRows, ite_eq_right full]
      exact ih tailSupport _ _ child.2

def standaloneValidHeaderSomeMemoFresh (query : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat) (memo : StandaloneValidHeaderSomeMemo) : Option Int × StandaloneValidHeaderSomeMemo :=
  if weights = [] then (none, memo) else
    if weights.length = 1 then (some 1, memo) else
      let result := standaloneValidHeaderSomeMemoRows query weights (standaloneValidHeaderAssemblies weights)
        (standaloneValidHeaderSomeCycle weights) memo
      match result.fst with
      | none => (none, result.snd)
      | some total => if 0 ≤ total then (some total, result.snd) else (none, result.snd)

theorem standalone_valid_header_some_memo_fresh_models (query : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (callback : StandaloneValidHeaderSomeMemoCallback weights.length query)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo) :
    (standaloneValidHeaderSomeMemoFresh query weights memo).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeMemoFresh query weights memo).snd := by
  have notEmpty : weights ≠ [] := by
    intro empty
    rw [empty] at nonempty
    simp only [List.length_nil] at nonempty
    omega
  by_cases singleton : weights.length = 1
  · obtain ⟨mass, same⟩ := List.length_eq_one_iff.mp singleton
    rw [standaloneValidHeaderSomeMemoFresh, ite_eq_right notEmpty, ite_eq_left singleton, same,
      list_header_mass_singleton]
    exact ⟨rfl, models⟩
  · have rows := standalone_valid_header_some_memo_rows_models query weights nonempty ordered callback
      (standaloneValidHeaderAssemblies weights) (fun _ member => member) (standaloneValidHeaderSomeCycle weights) memo models
    have scalar := standalone_valid_header_some_step_count weights (by omega)
      (fun word => (listHeaderMass word : Int)) (fun _ _ _ => rfl)
    obtain ⟨value, valid⟩ := rows
    change (standaloneValidHeaderSomeMemoRows query weights (standaloneValidHeaderAssemblies weights)
      (standaloneValidHeaderSomeCycle weights) memo).fst = some (standaloneValidHeaderSomeStep weights
        (fun word => (listHeaderMass word : Int))) at value
    rw [scalar] at value
    rw [standaloneValidHeaderSomeMemoFresh, ite_eq_right notEmpty, ite_eq_right singleton]
    dsimp only
    rw [value]
    dsimp only
    rw [ite_eq_left (Int.natCast_nonneg _)]
    exact ⟨rfl, valid⟩

theorem standalone_valid_header_some_memo_rows_congr (first second : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat) (rows : FiniteWeightedTable (List Nat))
    (same : ∀ entry ∈ rows, entry.fst.length ≠ weights.length → ∀ memo, first entry.fst memo = second entry.fst memo)
    (total : Int) (memo : StandaloneValidHeaderSomeMemo) :
    standaloneValidHeaderSomeMemoRows first weights rows total memo =
      standaloneValidHeaderSomeMemoRows second weights rows total memo := by
  induction rows generalizing total memo with
  | nil => rfl
  | cons entry rows ih =>
    have later : ∀ row ∈ rows, row.fst.length ≠ weights.length → ∀ current, first row.fst current = second row.fst current :=
      fun row member => same row (List.mem_cons_of_mem entry member)
    by_cases full : entry.fst.length = weights.length
    · rw [standaloneValidHeaderSomeMemoRows, standaloneValidHeaderSomeMemoRows, ite_eq_left full, ite_eq_left full]
      by_cases assertion : entry.fst = weights ∧ entry.snd = 1
      · rw [ite_eq_left assertion, ite_eq_left assertion]
        exact ih later total memo
      · rw [ite_eq_right assertion, ite_eq_right assertion]
    · rw [standaloneValidHeaderSomeMemoRows, standaloneValidHeaderSomeMemoRows,
        ite_eq_right full, ite_eq_right full, same entry (List.mem_cons_self) full memo]
      dsimp only
      cases result : (second entry.fst memo).fst with
      | none => rfl
      | some value => exact ih later _ _

theorem standalone_valid_header_some_memo_fresh_congr (first second : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat)
    (same : ∀ entry ∈ standaloneValidHeaderAssemblies weights, entry.fst.length ≠ weights.length →
      ∀ memo, first entry.fst memo = second entry.fst memo)
    (memo : StandaloneValidHeaderSomeMemo) :
    standaloneValidHeaderSomeMemoFresh first weights memo = standaloneValidHeaderSomeMemoFresh second weights memo := by
  unfold standaloneValidHeaderSomeMemoFresh
  rw [standalone_valid_header_some_memo_rows_congr first second weights _ same]

theorem standalone_valid_header_some_memo_rows_keep_keys (query : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat) (rows : FiniteWeightedTable (List Nat))
    (keeps : ∀ entry ∈ rows, entry.fst.length ≠ weights.length → ∀ current key,
      key ∈ current.map Prod.fst → key ∈ (query entry.fst current).snd.map Prod.fst)
    (total : Int) (memo : StandaloneValidHeaderSomeMemo) (key : List Nat)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderSomeMemoRows query weights rows total memo).snd.map Prod.fst := by
  induction rows generalizing total memo with
  | nil => exact member
  | cons entry rows ih =>
    have later : ∀ row ∈ rows, row.fst.length ≠ weights.length → ∀ current wanted,
        wanted ∈ current.map Prod.fst → wanted ∈ (query row.fst current).snd.map Prod.fst :=
      fun row inside => keeps row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.length = weights.length
    · rw [standaloneValidHeaderSomeMemoRows, ite_eq_left full]
      by_cases assertion : entry.fst = weights ∧ entry.snd = 1
      · rw [ite_eq_left assertion]
        exact ih later total memo member
      · rw [ite_eq_right assertion]
        exact member
    · have child := keeps entry (List.mem_cons_self) full memo key member
      rw [standaloneValidHeaderSomeMemoRows, ite_eq_right full]
      dsimp only
      cases value : (query entry.fst memo).fst with
      | none => exact child
      | some scalar => exact ih later _ _ child

theorem standalone_valid_header_some_memo_fresh_keep_keys (query : StandaloneValidHeaderSomeMemoQuery)
    (weights : List Nat)
    (keeps : ∀ entry ∈ standaloneValidHeaderAssemblies weights, entry.fst.length ≠ weights.length →
      ∀ current key, key ∈ current.map Prod.fst → key ∈ (query entry.fst current).snd.map Prod.fst)
    (memo : StandaloneValidHeaderSomeMemo) (key : List Nat) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderSomeMemoFresh query weights memo).snd.map Prod.fst := by
  unfold standaloneValidHeaderSomeMemoFresh
  split
  · exact member
  · split
    · exact member
    · have preserved := standalone_valid_header_some_memo_rows_keep_keys query weights
        (standaloneValidHeaderAssemblies weights) keeps (standaloneValidHeaderSomeCycle weights) memo key member
      dsimp only
      cases result : (standaloneValidHeaderSomeMemoRows query weights (standaloneValidHeaderAssemblies weights)
        (standaloneValidHeaderSomeCycle weights) memo).fst with
      | none => dsimp only; exact preserved
      | some value => dsimp only; split <;> exact preserved

end ReducibleFlow.Formal

