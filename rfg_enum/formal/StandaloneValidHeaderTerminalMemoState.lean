module
public import StandaloneValidHeaderTerminalNativeCounts

@[expose] public section

/-! Exact unbounded terminal cache keys preserve a,b,ordinary as supplied.
Stored tables are the ENTIRE actual functional terminal value, including
untrimmed zero rows. No canonicalization swaps the two marked roles. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTerminalKey := Nat × Nat × List Nat
abbrev StandaloneValidHeaderTerminalMemo := List (StandaloneValidHeaderTerminalKey × FiniteWeightedTable Nat)

def StandaloneValidHeaderTerminalMemoModels (memo : StandaloneValidHeaderTerminalMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo,
    entry.snd = standaloneValidHeaderTerminal entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd

def standaloneValidHeaderTerminalMemoStore (key : StandaloneValidHeaderTerminalKey)
    (table : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderTerminalMemo) :
    StandaloneValidHeaderTerminalMemo :=
  (key, table) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_terminal_memo_empty_models : StandaloneValidHeaderTerminalMemoModels [] :=
  ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_terminal_memo_lookup (memo : StandaloneValidHeaderTerminalMemo)
    (models : StandaloneValidHeaderTerminalMemoModels memo) (key : StandaloneValidHeaderTerminalKey)
    (table : FiniteWeightedTable Nat) (found : memo.lookup key = some table) :
    table = standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key, table) (by rw [same]; simp)

theorem standalone_valid_header_terminal_memo_store_models (memo : StandaloneValidHeaderTerminalMemo)
    (models : StandaloneValidHeaderTerminalMemoModels memo) (key : StandaloneValidHeaderTerminalKey)
    (table : FiniteWeightedTable Nat)
    (correct : table = standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd) :
    StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalMemoStore key table memo) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) models.1
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry
      exact correct
    · exact models.2 entry (List.mem_filter.mp old).1

theorem standalone_valid_header_terminal_memo_store_getter (memo : StandaloneValidHeaderTerminalMemo)
    (key : StandaloneValidHeaderTerminalKey) (table : FiniteWeightedTable Nat) :
    (standaloneValidHeaderTerminalMemoStore key table memo).lookup key = some table :=
  List.lookup_cons_self

theorem standalone_valid_header_terminal_memo_store_keeps_key (memo : StandaloneValidHeaderTerminalMemo)
    (stamp key : StandaloneValidHeaderTerminalKey) (table : FiniteWeightedTable Nat)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTerminalMemoStore stamp table memo).map Prod.fst := by
  obtain ⟨entry, old, same⟩ := List.mem_map.mp member
  by_cases equal : key = stamp
  · rw [equal]
    change stamp ∈ stamp :: _
    exact List.mem_cons_self
  · apply List.mem_cons.mpr
    right
    apply List.mem_map.mpr
    refine ⟨entry, List.mem_filter.mpr ⟨old, ?_⟩, same⟩
    simp only [same, bne_iff_ne]
    exact equal

end ReducibleFlow.Formal

