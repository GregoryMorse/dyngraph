module
public import StandaloneValidHeaderTerminalMemoState

@[expose] public section

/-! Actual cold-miss call order: first-insertion Counter roots, sorted
histogram Cartesian subsets, recursive child before branch updates.
The accumulated write transcript uses the already proved full Counter
return operator; no child cache or source table correctness is assumed. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTerminalMemoQuery := Nat → Nat → List Nat → StandaloneValidHeaderTerminalMemo →
  FiniteWeightedTable Nat × StandaloneValidHeaderTerminalMemo

def StandaloneValidHeaderTerminalMemoCallback (bound : Nat) (query : StandaloneValidHeaderTerminalMemoQuery) : Prop :=
  ∀ a b ordinary, ordinary.length < bound → ∀ memo, StandaloneValidHeaderTerminalMemoModels memo →
    (query a b ordinary memo).fst = standaloneValidHeaderTerminal a b ordinary ∧
      StandaloneValidHeaderTerminalMemoModels (query a b ordinary memo).snd

def standaloneValidHeaderTerminalMemoChoices (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (root : Nat × Int) : List (List Nat × List Nat × Nat) →
      FiniteWeightedTable Nat → StandaloneValidHeaderTerminalMemo →
      FiniteWeightedTable Nat × StandaloneValidHeaderTerminalMemo
  | [], entries, memo => (entries, memo)
  | choice :: choices, entries, memo =>
    let child := query root.fst b choice.fst memo
    let next := entries ++ standaloneValidHeaderTerminalBranch a root choice child.fst
    standaloneValidHeaderTerminalMemoChoices query a b root choices next child.snd

theorem standalone_valid_header_terminal_memo_choices_models (query : StandaloneValidHeaderTerminalMemoQuery)
    (bound a b : Nat) (callback : StandaloneValidHeaderTerminalMemoCallback bound query) (root : Nat × Int)
    (choices : List (List Nat × List Nat × Nat)) (smaller : ∀ choice ∈ choices, choice.fst.length < bound)
    (entries : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo)
    (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (standaloneValidHeaderTerminalMemoChoices query a b root choices entries memo).fst =
      entries ++ choices.flatMap (fun choice => standaloneValidHeaderTerminalBranch a root choice
        (standaloneValidHeaderTerminal root.fst b choice.fst)) ∧
    StandaloneValidHeaderTerminalMemoModels
      (standaloneValidHeaderTerminalMemoChoices query a b root choices entries memo).snd := by
  induction choices generalizing entries memo with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons choice choices ih =>
    have child := callback root.fst b choice.fst (smaller choice (by simp)) memo models
    have later := ih (fun next member => smaller next (by simp [member]))
      (entries ++ standaloneValidHeaderTerminalBranch a root choice (query root.fst b choice.fst memo).fst)
      (query root.fst b choice.fst memo).snd child.2
    constructor
    · change (standaloneValidHeaderTerminalMemoChoices query a b root choices
        (entries ++ standaloneValidHeaderTerminalBranch a root choice (query root.fst b choice.fst memo).fst)
        (query root.fst b choice.fst memo).snd).fst = _
      rw [later.1, child.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderTerminalMemoRoots (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat) : List (Nat × Int) → FiniteWeightedTable Nat →
      StandaloneValidHeaderTerminalMemo → FiniteWeightedTable Nat × StandaloneValidHeaderTerminalMemo
  | [], entries, memo => (entries, memo)
  | root :: roots, entries, memo =>
    let next := standaloneValidHeaderTerminalMemoChoices query a b root
      (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])) entries memo
    standaloneValidHeaderTerminalMemoRoots query a b ordinary roots next.fst next.snd

theorem standalone_valid_header_terminal_memo_roots_models (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat)
    (callback : StandaloneValidHeaderTerminalMemoCallback ordinary.length query)
    (roots : List (Nat × Int)) (actual : ∀ root ∈ roots, root ∈ standaloneValidHeaderMassCounter ordinary)
    (entries : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo)
    (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (standaloneValidHeaderTerminalMemoRoots query a b ordinary roots entries memo).fst =
      entries ++ roots.flatMap (fun root =>
        (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])).flatMap
          (fun choice => standaloneValidHeaderTerminalBranch a root choice
            (standaloneValidHeaderTerminal root.fst b choice.fst))) ∧
    StandaloneValidHeaderTerminalMemoModels
      (standaloneValidHeaderTerminalMemoRoots query a b ordinary roots entries memo).snd := by
  induction roots generalizing entries memo with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons root roots ih =>
    have selected := standalone_valid_header_terminal_memo_choices_models query ordinary.length a b callback root
      (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst]))
      (fun choice member => standalone_valid_header_terminal_child_strict ordinary root (actual root (by simp)) choice member)
      entries memo models
    have later := ih (fun next member => actual next (by simp [member]))
      (standaloneValidHeaderTerminalMemoChoices query a b root
        (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])) entries memo).fst
      (standaloneValidHeaderTerminalMemoChoices query a b root
        (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst])) entries memo).snd selected.2
    constructor
    · change (standaloneValidHeaderTerminalMemoRoots query a b ordinary roots _ _).fst = _
      rw [later.1, selected.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderTerminalMemoFresh (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat) (memo : StandaloneValidHeaderTerminalMemo) :
    FiniteWeightedTable Nat × StandaloneValidHeaderTerminalMemo :=
  let result := standaloneValidHeaderTerminalMemoRoots query a b ordinary (standaloneValidHeaderMassCounter ordinary)
    (standaloneValidHeaderTerminalFlatEntries a b ordinary) memo
  (standaloneValidHeaderTerminalCounterReturn result.fst, result.snd)

theorem standalone_valid_header_terminal_memo_fresh_models (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat)
    (callback : StandaloneValidHeaderTerminalMemoCallback ordinary.length query)
    (memo : StandaloneValidHeaderTerminalMemo) (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (standaloneValidHeaderTerminalMemoFresh query a b ordinary memo).fst =
      standaloneValidHeaderTerminalStep a b ordinary standaloneValidHeaderTerminal ∧
    StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalMemoFresh query a b ordinary memo).snd := by
  have roots := standalone_valid_header_terminal_memo_roots_models query a b ordinary callback
    (standaloneValidHeaderMassCounter ordinary) (fun _ member => member)
    (standaloneValidHeaderTerminalFlatEntries a b ordinary) memo models
  constructor
  · change standaloneValidHeaderTerminalCounterReturn _ = _
    rw [roots.1]
    rfl
  · exact roots.2

def StandaloneValidHeaderTerminalMemoKeepsKeys (bound : Nat) (query : StandaloneValidHeaderTerminalMemoQuery) : Prop :=
  ∀ a b ordinary, ordinary.length < bound → ∀ memo key, key ∈ memo.map Prod.fst →
    key ∈ (query a b ordinary memo).snd.map Prod.fst

theorem standalone_valid_header_terminal_memo_choices_keep_keys (query : StandaloneValidHeaderTerminalMemoQuery)
    (bound a b : Nat) (callback : StandaloneValidHeaderTerminalMemoKeepsKeys bound query) (root : Nat × Int)
    (choices : List (List Nat × List Nat × Nat)) (smaller : ∀ choice ∈ choices, choice.fst.length < bound)
    (entries : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo)
    (key : StandaloneValidHeaderTerminalKey) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTerminalMemoChoices query a b root choices entries memo).snd.map Prod.fst := by
  induction choices generalizing entries memo with
  | nil => exact member
  | cons choice choices ih =>
    have child := callback root.fst b choice.fst (smaller choice (by simp)) memo key member
    exact ih (fun next inside => smaller next (by simp [inside])) _ _ child

theorem standalone_valid_header_terminal_memo_roots_keep_keys (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat)
    (callback : StandaloneValidHeaderTerminalMemoKeepsKeys ordinary.length query)
    (roots : List (Nat × Int)) (actual : ∀ root ∈ roots, root ∈ standaloneValidHeaderMassCounter ordinary)
    (entries : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo)
    (key : StandaloneValidHeaderTerminalKey) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTerminalMemoRoots query a b ordinary roots entries memo).snd.map Prod.fst := by
  induction roots generalizing entries memo with
  | nil => exact member
  | cons root roots ih =>
    have selected := standalone_valid_header_terminal_memo_choices_keep_keys query ordinary.length a b callback root
      (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst]))
      (fun choice inside => standalone_valid_header_terminal_child_strict ordinary root (actual root (by simp)) choice inside)
      entries memo key member
    exact ih (fun next inside => actual next (by simp [inside])) _ _ selected

theorem standalone_valid_header_terminal_memo_fresh_keeps_keys (query : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat)
    (callback : StandaloneValidHeaderTerminalMemoKeepsKeys ordinary.length query)
    (memo : StandaloneValidHeaderTerminalMemo) (key : StandaloneValidHeaderTerminalKey)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTerminalMemoFresh query a b ordinary memo).snd.map Prod.fst :=
  standalone_valid_header_terminal_memo_roots_keep_keys query a b ordinary callback
    (standaloneValidHeaderMassCounter ordinary) (fun _ inside => inside)
    (standaloneValidHeaderTerminalFlatEntries a b ordinary) memo key member

theorem standalone_valid_header_terminal_memo_choices_congr (first second : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (root : Nat × Int) (choices : List (List Nat × List Nat × Nat))
    (same : ∀ choice ∈ choices, ∀ memo, first root.fst b choice.fst memo = second root.fst b choice.fst memo)
    (entries : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo) :
    standaloneValidHeaderTerminalMemoChoices first a b root choices entries memo =
      standaloneValidHeaderTerminalMemoChoices second a b root choices entries memo := by
  induction choices generalizing entries memo with
  | nil => rfl
  | cons choice choices ih =>
    simp only [standaloneValidHeaderTerminalMemoChoices, same choice (by simp)]
    exact ih (fun next inside => same next (by simp [inside])) _ _

theorem standalone_valid_header_terminal_memo_roots_congr (first second : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat) (roots : List (Nat × Int))
    (same : ∀ root ∈ roots, ∀ choice ∈ standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst]),
      ∀ memo, first root.fst b choice.fst memo = second root.fst b choice.fst memo)
    (entries : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo) :
    standaloneValidHeaderTerminalMemoRoots first a b ordinary roots entries memo =
      standaloneValidHeaderTerminalMemoRoots second a b ordinary roots entries memo := by
  induction roots generalizing entries memo with
  | nil => rfl
  | cons root roots ih =>
    have choices := standalone_valid_header_terminal_memo_choices_congr first second a b root
      (standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst]))
      (same root (by simp)) entries memo
    simp only [standaloneValidHeaderTerminalMemoRoots, choices]
    exact ih (fun next inside => same next (by simp [inside])) _ _

theorem standalone_valid_header_terminal_memo_fresh_congr (first second : StandaloneValidHeaderTerminalMemoQuery)
    (a b : Nat) (ordinary : List Nat)
    (same : ∀ root ∈ standaloneValidHeaderMassCounter ordinary,
      ∀ choice ∈ standaloneValidHeaderSubsetPairs (standaloneValidHeaderSubtract ordinary [root.fst]), ∀ memo,
        first root.fst b choice.fst memo = second root.fst b choice.fst memo)
    (memo : StandaloneValidHeaderTerminalMemo) :
    standaloneValidHeaderTerminalMemoFresh first a b ordinary memo =
      standaloneValidHeaderTerminalMemoFresh second a b ordinary memo := by
  have roots := standalone_valid_header_terminal_memo_roots_congr first second a b ordinary
    (standaloneValidHeaderMassCounter ordinary) same (standaloneValidHeaderTerminalFlatEntries a b ordinary) memo
  unfold standaloneValidHeaderTerminalMemoFresh
  rw [roots]

end ReducibleFlow.Formal

