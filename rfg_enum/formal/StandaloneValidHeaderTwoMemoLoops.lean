module
public import StandaloneValidHeaderTwoMemoState

@[expose] public section

/-! The actual scalar assembly order with a recursively cached child call
before each +=, and its changed cache threaded into the next source row. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTwoMemoQuery  := StandaloneValidHeaderTwoKey → StandaloneValidHeaderTwoMemo →
  Option Int × StandaloneValidHeaderTwoMemo

def StandaloneValidHeaderTwoMemoCallback (bound : Nat) (query : StandaloneValidHeaderTwoMemoQuery) : Prop :=
  ∀ word, word.snd.snd.length < bound → 0 < word.fst → word.fst ≤ word.snd.fst → sortedMassList word.snd.snd = word.snd.snd →
    ∀ memo, StandaloneValidHeaderTwoMemoModels memo →
      (query word memo).fst = some (listTwoHeaderMass word.fst word.snd.fst word.snd.snd : Int) ∧ StandaloneValidHeaderTwoMemoModels (query word memo).snd

def standaloneValidHeaderTwoMemoRows (query : StandaloneValidHeaderTwoMemoQuery) (key : StandaloneValidHeaderTwoKey) :
    FiniteWeightedTable StandaloneValidHeaderTwoKey → Int → StandaloneValidHeaderTwoMemo →
    Option Int × StandaloneValidHeaderTwoMemo
  | [], total, memo => (some total, memo)
  | entry :: rows, total, memo =>
    if entry.fst.snd.snd.length = key.snd.snd.length then
      if entry.fst = key ∧ entry.snd = 1 then
        standaloneValidHeaderTwoMemoRows query key rows total memo
      else (none, memo)
    else
      let child := query entry.fst memo
      match child.fst with
      | none => (none, child.snd)
      | some value => standaloneValidHeaderTwoMemoRows query key rows
          (total + standaloneValidHeaderSomeSign ((key.snd.snd.length + 2) - (entry.fst.snd.snd.length + 2)) * entry.snd * value) child.snd

theorem standalone_valid_header_two_memo_written_row_step (query : StandaloneValidHeaderTwoMemoQuery)
    (key : StandaloneValidHeaderTwoKey) (entry : StandaloneValidHeaderTwoKey × Int)
    (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey) (total : Int) (memo : StandaloneValidHeaderTwoMemo) :
    standaloneValidHeaderTwoMemoRows query key (entry :: rows) total memo =
      if entry.fst.snd.snd.length + 2 = key.snd.snd.length + 2 then
        if entry.fst = key ∧ entry.snd = 1 then standaloneValidHeaderTwoMemoRows query key rows total memo
        else (none, memo)
      else
        let child := query entry.fst memo
        match child.fst with
        | none => (none, child.snd)
        | some value => standaloneValidHeaderTwoMemoRows query key rows
            (total + standaloneValidHeaderSomeSign ((key.snd.snd.length + 2) - (entry.fst.snd.snd.length + 2)) *
              entry.snd * value) child.snd := by
  rw [standaloneValidHeaderTwoMemoRows]
  simp only [Nat.add_right_cancel_iff]

theorem standalone_valid_header_two_memo_rows_models (query : StandaloneValidHeaderTwoMemoQuery)
    (key : StandaloneValidHeaderTwoKey) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (callback : StandaloneValidHeaderTwoMemoCallback key.snd.snd.length query)
    (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey)
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd)
    (total : Int) (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo) :
    (standaloneValidHeaderTwoMemoRows query key rows total memo).fst =
      some (standaloneValidHeaderTwoRows key.snd.snd (fun first second word => (listTwoHeaderMass first second word : Int)) rows total) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoMemoRows query key rows total memo).snd := by
  induction rows generalizing total memo with
  | nil => exact ⟨rfl, models⟩
  | cons entry rows ih =>
    have member := support entry (List.mem_cons_self)
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd :=
      fun row inside => support row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.snd.snd.length = key.snd.snd.length
    · have assertion := standalone_valid_header_two_full_size_assertion key.fst key.snd.fst key.snd.snd orderedRoots ordered entry member full
      rw [standaloneValidHeaderTwoMemoRows, ite_eq_left full, ite_eq_left assertion,
        standaloneValidHeaderTwoRows, ite_eq_left full]
      exact ih tailSupport total memo models
    · have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
      have child := callback entry.fst
        (standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member full) roots.1 roots.2
        (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) memo models
      rw [standaloneValidHeaderTwoMemoRows, ite_eq_right full]
      dsimp only
      rw [child.1, standaloneValidHeaderTwoRows, ite_eq_right full]
      exact ih tailSupport _ _ child.2

def standaloneValidHeaderTwoMemoFresh (query : StandaloneValidHeaderTwoMemoQuery)
    (key : StandaloneValidHeaderTwoKey) (memo : StandaloneValidHeaderTwoMemo) : Option Int × StandaloneValidHeaderTwoMemo :=
  if 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ key.snd.snd = sortedMassList key.snd.snd then
    let result := standaloneValidHeaderTwoMemoRows query key
      (standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd)
      ((standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd).map Prod.snd).sum memo
    match result.fst with
    | none => (none, result.snd)
    | some total => if 0 ≤ total then (some total, result.snd) else (none, result.snd)
  else (none, memo)

theorem standalone_valid_header_two_memo_fresh_models (query : StandaloneValidHeaderTwoMemoQuery)
    (key : StandaloneValidHeaderTwoKey) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (callback : StandaloneValidHeaderTwoMemoCallback key.snd.snd.length query)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo) :
    (standaloneValidHeaderTwoMemoFresh query key memo).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoMemoFresh query key memo).snd := by
  have rows := standalone_valid_header_two_memo_rows_models query key positive orderedRoots ordered callback
    (standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd) (fun _ member => member)
    ((standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd).map Prod.snd).sum memo models
  have scalar := standalone_valid_header_two_step_count key.fst key.snd.fst key.snd.snd
    (fun first second word => (listTwoHeaderMass first second word : Int)) (fun _ _ _ => rfl)
  obtain ⟨value, valid⟩ := rows
  change (standaloneValidHeaderTwoMemoRows query key
    (standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd)
    ((standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd).map Prod.snd).sum memo).fst =
      some (standaloneValidHeaderTwoStep key.fst key.snd.fst key.snd.snd
        (fun first second word => (listTwoHeaderMass first second word : Int))) at value
  rw [scalar] at value
  rw [standaloneValidHeaderTwoMemoFresh, ite_eq_left ⟨positive, orderedRoots, ordered.symm⟩]
  dsimp only
  rw [value]
  dsimp only
  rw [ite_eq_left (Int.natCast_nonneg _)]
  exact ⟨rfl, valid⟩

theorem standalone_valid_header_two_memo_rows_congr (first second : StandaloneValidHeaderTwoMemoQuery)
    (key : StandaloneValidHeaderTwoKey) (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey)
    (same : ∀ entry ∈ rows, entry.fst.snd.snd.length ≠ key.snd.snd.length → ∀ memo, first entry.fst memo = second entry.fst memo)
    (total : Int) (memo : StandaloneValidHeaderTwoMemo) :
    standaloneValidHeaderTwoMemoRows first key rows total memo =
      standaloneValidHeaderTwoMemoRows second key rows total memo := by
  induction rows generalizing total memo with
  | nil => rfl
  | cons entry rows ih =>
    have later : ∀ row ∈ rows, row.fst.snd.snd.length ≠ key.snd.snd.length → ∀ current, first row.fst current = second row.fst current :=
      fun row member => same row (List.mem_cons_of_mem entry member)
    by_cases full : entry.fst.snd.snd.length = key.snd.snd.length
    · rw [standaloneValidHeaderTwoMemoRows, standaloneValidHeaderTwoMemoRows, ite_eq_left full, ite_eq_left full]
      by_cases assertion : entry.fst = key ∧ entry.snd = 1
      · rw [ite_eq_left assertion, ite_eq_left assertion]
        exact ih later total memo
      · rw [ite_eq_right assertion, ite_eq_right assertion]
    · rw [standaloneValidHeaderTwoMemoRows, standaloneValidHeaderTwoMemoRows,
        ite_eq_right full, ite_eq_right full, same entry (List.mem_cons_self) full memo]
      dsimp only
      cases result : (second entry.fst memo).fst with
      | none => rfl
      | some value => exact ih later _ _

theorem standalone_valid_header_two_memo_fresh_congr (first second : StandaloneValidHeaderTwoMemoQuery)
    (key : StandaloneValidHeaderTwoKey)
    (same : ∀ entry ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd, entry.fst.snd.snd.length ≠ key.snd.snd.length →
      ∀ memo, first entry.fst memo = second entry.fst memo)
    (memo : StandaloneValidHeaderTwoMemo) :
    standaloneValidHeaderTwoMemoFresh first key memo = standaloneValidHeaderTwoMemoFresh second key memo := by
  unfold standaloneValidHeaderTwoMemoFresh
  rw [standalone_valid_header_two_memo_rows_congr first second key _ same]

theorem standalone_valid_header_two_memo_rows_keep_keys (query : StandaloneValidHeaderTwoMemoQuery)
    (parent : StandaloneValidHeaderTwoKey) (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey)
    (keeps : ∀ entry ∈ rows, entry.fst.snd.snd.length ≠ parent.snd.snd.length → ∀ current key,
      key ∈ current.map Prod.fst → key ∈ (query entry.fst current).snd.map Prod.fst)
    (total : Int) (memo : StandaloneValidHeaderTwoMemo) (key : StandaloneValidHeaderTwoKey)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTwoMemoRows query parent rows total memo).snd.map Prod.fst := by
  induction rows generalizing total memo with
  | nil => exact member
  | cons entry rows ih =>
    have later : ∀ row ∈ rows, row.fst.snd.snd.length ≠ parent.snd.snd.length → ∀ current wanted,
        wanted ∈ current.map Prod.fst → wanted ∈ (query row.fst current).snd.map Prod.fst :=
      fun row inside => keeps row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.snd.snd.length = parent.snd.snd.length
    · rw [standaloneValidHeaderTwoMemoRows, ite_eq_left full]
      by_cases assertion : entry.fst = parent ∧ entry.snd = 1
      · rw [ite_eq_left assertion]
        exact ih later total memo member
      · rw [ite_eq_right assertion]
        exact member
    · have child := keeps entry (List.mem_cons_self) full memo key member
      rw [standaloneValidHeaderTwoMemoRows, ite_eq_right full]
      dsimp only
      cases value : (query entry.fst memo).fst with
      | none => exact child
      | some scalar => exact ih later _ _ child

theorem standalone_valid_header_two_memo_fresh_keep_keys (query : StandaloneValidHeaderTwoMemoQuery)
    (parent : StandaloneValidHeaderTwoKey)
    (keeps : ∀ entry ∈ standaloneValidHeaderTwoAssemblies parent.fst parent.snd.fst parent.snd.snd,
      entry.fst.snd.snd.length ≠ parent.snd.snd.length → ∀ current key,
      key ∈ current.map Prod.fst → key ∈ (query entry.fst current).snd.map Prod.fst)
    (memo : StandaloneValidHeaderTwoMemo) (key : StandaloneValidHeaderTwoKey) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTwoMemoFresh query parent memo).snd.map Prod.fst := by
  unfold standaloneValidHeaderTwoMemoFresh
  split
  · have preserved := standalone_valid_header_two_memo_rows_keep_keys query parent
      (standaloneValidHeaderTwoAssemblies parent.fst parent.snd.fst parent.snd.snd) keeps
      ((standaloneValidHeaderTerminal parent.fst parent.snd.fst parent.snd.snd).map Prod.snd).sum memo key member
    dsimp only
    cases result : (standaloneValidHeaderTwoMemoRows query parent
      (standaloneValidHeaderTwoAssemblies parent.fst parent.snd.fst parent.snd.snd)
      ((standaloneValidHeaderTerminal parent.fst parent.snd.fst parent.snd.snd).map Prod.snd).sum memo).fst with
    | none => dsimp only; exact preserved
    | some value => dsimp only; split <;> exact preserved
  · exact member

end ReducibleFlow.Formal

