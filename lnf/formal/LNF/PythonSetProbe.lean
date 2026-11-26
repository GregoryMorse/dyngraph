module

import LNF.PythonSetMutation
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Dvd

public section

/-! Literal CPython 3.9.25 frozen-key set_lookkey probe windows, partial
returns, cached-hash/identity/equality API branches and wrapped bitwise
outer-state updates. Equality is a stable-key semantic boundary; its
integer implementation/cost and heap/type binding remain open. This file
derives <=10 inspected slots per actual round and perturb elimination,
not a constant-time lookup or an assumed outer-round budget. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive PythonSetProbeEntry (V : Type u) where
  | empty
  | dummy
  | active (key : V) (identity : Nat) (cachedHash : Int)

@[expose] def pythonSetProbeWindow (capacity index : Nat) : List Nat :=
  if index + 9 < capacity then (List.range 10).map (fun offset => index + offset) else [index]

theorem pythonSetProbeWindow_length (capacity index : Nat) :
    (pythonSetProbeWindow capacity index).length ≤ 10 := by
  unfold pythonSetProbeWindow
  split <;> simp

theorem pythonSetProbeWindow_indices (capacity index : Nat) (inside : index < capacity)
    (position : Nat) (present : position ∈ pythonSetProbeWindow capacity index) : position < capacity := by
  by_cases fits : index + 9 < capacity
  · simp only [pythonSetProbeWindow, ite_eq_left fits] at present
    obtain ⟨offset, included, rfl⟩ := List.mem_map.mp present
    have small := List.mem_range.mp included
    omega
  · simp only [pythonSetProbeWindow, ite_eq_right fits, List.mem_singleton] at present
    exact present ▸ inside

/-- Keys are decoded stable non-Unicode objects. A dummy has cached hash
-1 and is skipped for valid query hashes. Equality calls are counted,
without assigning their physical cost or assuming their implementation. -/
@[expose] def pythonSetProbeTest (query : V) (identity : Nat) (hash : Int) : PythonSetProbeEntry V → Option Bool × Nat
  | .empty => (some false, 0)
  | .dummy => (none, 0)
  | .active key pointer cached =>
      if cached = hash then
        if pointer = identity then (some true, 0)
        else (if key = query then some true else none, 1)
      else (none, 0)

theorem pythonSetProbeTest_comparisons (query : V) (identity : Nat) (hash : Int) (entry : PythonSetProbeEntry V) :
    (pythonSetProbeTest query identity hash entry).2 ≤ 1 := by
  cases entry with
  | empty | dummy => exact Nat.zero_le 1
  | active key pointer cached =>
    by_cases matching : cached = hash <;> by_cases identical : pointer = identity <;>
      simp [pythonSetProbeTest, matching, identical]

@[expose] def pythonSetProbeScan (table : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int) :
    List Nat → Option (Nat × Bool) × List Nat × Nat
  | [] => (none, [], 0)
  | position :: rest =>
      let test := pythonSetProbeTest query identity hash (table position)
      match test.1 with
      | some active => (some (position, active), [position], test.2)
      | none =>
          let tail := pythonSetProbeScan table query identity hash rest
          (tail.1, position :: tail.2.1, test.2 + tail.2.2)

theorem pythonSetProbeScan_prefix (table : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int) (window : List Nat) :
    ∃ remaining, (pythonSetProbeScan table query identity hash window).2.1 ++ remaining = window := by
  induction window with
  | nil => exact ⟨[], rfl⟩
  | cons position rest ih =>
    cases test : (pythonSetProbeTest query identity hash (table position)).1 with
    | some active => exact ⟨rest, by simp only [pythonSetProbeScan, test, List.singleton_append]⟩
    | none =>
      obtain ⟨remaining, same⟩ := ih
      exact ⟨remaining, by simpa only [pythonSetProbeScan, test, List.cons_append] using congrArg (List.cons position) same⟩

theorem pythonSetProbeScan_work (table : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int) (window : List Nat) :
    (pythonSetProbeScan table query identity hash window).2.1.length ≤ window.length ∧
    (pythonSetProbeScan table query identity hash window).2.2 ≤ (pythonSetProbeScan table query identity hash window).2.1.length := by
  induction window with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | cons position rest ih =>
    have comparisons := pythonSetProbeTest_comparisons query identity hash (table position)
    cases test : (pythonSetProbeTest query identity hash (table position)).1 with
    | some active =>
      simp only [pythonSetProbeScan, test, List.length_cons, List.length_nil]
      exact ⟨by omega, comparisons⟩
    | none =>
      simp only [pythonSetProbeScan, test, List.length_cons]
      exact ⟨Nat.succ_le_succ ih.1, by omega⟩

theorem pythonSetProbeScan_subset (table : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int) (window : List Nat) :
    (pythonSetProbeScan table query identity hash window).2.1 ⊆ window := by
  obtain ⟨remaining, same⟩ := pythonSetProbeScan_prefix table query identity hash window
  intro position present
  have included := List.mem_append.mpr (Or.inl present :
    position ∈ (pythonSetProbeScan table query identity hash window).2.1 ∨ position ∈ remaining)
  rwa [same] at included

theorem pythonSetProbeScan_found (table : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int) (window : List Nat)
    (answer : Nat × Bool) (found : (pythonSetProbeScan table query identity hash window).1 = some answer) :
    ∃ before, (pythonSetProbeScan table query identity hash window).2.1 = before ++ [answer.1] ∧
      (pythonSetProbeTest query identity hash (table answer.1)).1 = some answer.2 := by
  induction window with
  | nil => cases found
  | cons position rest ih =>
    cases test : (pythonSetProbeTest query identity hash (table position)).1 with
    | some active =>
      have same : (position, active) = answer := Option.some.inj (by simpa only [pythonSetProbeScan, test] using found)
      rw [← same]
      exact ⟨[], by simp only [pythonSetProbeScan, test, List.nil_append], test⟩
    | none =>
      have tailFound : (pythonSetProbeScan table query identity hash rest).1 = some answer := by
        simpa only [pythonSetProbeScan, test] using found
      obtain ⟨before, same, hit⟩ := ih tailFound
      refine ⟨position :: before, ?_, hit⟩
      simpa only [pythonSetProbeScan, test, List.cons_append] using congrArg (List.cons position) same

structure PythonSetProbeState where
  index : Nat
  perturb : Nat

@[expose] def pythonSetProbeInitial (tableBits hashWord : Nat) : PythonSetProbeState :=
  ⟨hashWord &&& (2 ^ tableBits - 1), hashWord⟩

theorem pythonSetProbeInitial_inside (tableBits hashWord : Nat) :
    (pythonSetProbeInitial tableBits hashWord).index < 2 ^ tableBits := by
  simp only [pythonSetProbeInitial, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pythonSetProbeWindow_no_word_overflow (index : Nat) (signedSize : index < 2 ^ 63) :
    index + 9 < 2 ^ 64 := by
  have wider : 2 ^ 63 + 9 < 2 ^ 64 := by decide
  omega

@[expose] def pythonSetProbeAdvance (wordBits tableBits : Nat) (state : PythonSetProbeState) : PythonSetProbeState :=
  let perturb := state.perturb >>> 5
  ⟨((state.index * 5 + 1 + perturb) % 2 ^ wordBits) &&& (2 ^ tableBits - 1), perturb⟩

theorem pythonSetProbeAdvance_decode (wordBits tableBits : Nat) (fits : tableBits ≤ wordBits) (state : PythonSetProbeState) :
    (pythonSetProbeAdvance wordBits tableBits state).index =
      (state.index * 5 + 1 + state.perturb / 32) % 2 ^ tableBits := by
  have divides : 2 ^ tableBits ∣ 2 ^ wordBits := by
    refine ⟨2 ^ (wordBits - tableBits), ?_⟩
    rw [← Nat.pow_add]
    congr 1
    omega
  simp only [pythonSetProbeAdvance, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ divides, Nat.shiftRight_eq_div_pow, Nat.reducePow]

theorem pythonSetProbeAdvance_inside (wordBits tableBits : Nat) (state : PythonSetProbeState) :
    (pythonSetProbeAdvance wordBits tableBits state).index < 2 ^ tableBits := by
  simp only [pythonSetProbeAdvance, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

@[expose] def pythonSetProbeStates (wordBits tableBits : Nat) (initial : PythonSetProbeState) : Nat → PythonSetProbeState
  | 0 => initial
  | rounds + 1 => pythonSetProbeAdvance wordBits tableBits (pythonSetProbeStates wordBits tableBits initial rounds)

theorem pythonSetProbeStates_perturb (wordBits tableBits : Nat) (initial : PythonSetProbeState) (rounds : Nat) :
    (pythonSetProbeStates wordBits tableBits initial rounds).perturb = initial.perturb >>> (5 * rounds) := by
  induction rounds with
  | zero => simp [pythonSetProbeStates]
  | succ rounds ih =>
    simp only [pythonSetProbeStates, pythonSetProbeAdvance, ih]
    rw [← Nat.shiftRight_add]
    congr 1

theorem pythonSetProbeStates_thirteen (tableBits : Nat) (initial : PythonSetProbeState)
    (word : initial.perturb < 2 ^ 64) :
    (pythonSetProbeStates 64 tableBits initial 13).perturb = 0 := by
  rw [pythonSetProbeStates_perturb]
  apply Nat.shiftRight_eq_zero
  have wider : 2 ^ 64 ≤ 2 ^ (5 * 13) := by decide
  exact Nat.lt_of_lt_of_le word wider

theorem pythonSetProbeAdvance_zero (wordBits tableBits : Nat) (fits : tableBits ≤ wordBits) (state : PythonSetProbeState)
    (zero : state.perturb = 0) :
    (pythonSetProbeAdvance wordBits tableBits state).index = (state.index * 5 + 1) % 2 ^ tableBits ∧
    (pythonSetProbeAdvance wordBits tableBits state).perturb = 0 := by
  constructor
  · simp only [pythonSetProbeAdvance_decode wordBits tableBits fits, zero, Nat.zero_div, Nat.add_zero]
  · simp [pythonSetProbeAdvance, zero]

inductive PythonSetProbeRun (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int) : PythonSetProbeState → Nat × Bool → List Nat → Nat → Nat → Prop where
  | found {state : PythonSetProbeState} {answer : Nat × Bool} :
      (pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = some answer →
      PythonSetProbeRun table wordBits tableBits query identity hash state answer
        (pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)).2.1 1
        (pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)).2.2
  | next {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} :
      (pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = none →
      PythonSetProbeRun table wordBits tableBits query identity hash (pythonSetProbeAdvance wordBits tableBits state) answer positions rounds comparisons →
      PythonSetProbeRun table wordBits tableBits query identity hash state answer
        ((pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)).2.1 ++ positions)
        (rounds + 1) ((pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)).2.2 + comparisons)

theorem pythonSetProbeRun_work (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash state answer positions rounds comparisons) :
    positions.length ≤ 10 * rounds ∧ comparisons ≤ positions.length := by
  induction run with
  | @found state answer hit =>
    have work := pythonSetProbeScan_work table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)
    exact ⟨Nat.le_trans work.1 (pythonSetProbeWindow_length _ _), work.2⟩
  | @next state answer positions rounds comparisons missing tail ih =>
    have work := pythonSetProbeScan_work table query identity hash (pythonSetProbeWindow (2 ^ tableBits) state.index)
    have slots := Nat.le_trans work.1 (pythonSetProbeWindow_length _ _)
    simp only [List.length_append, Nat.mul_add, Nat.mul_one]
    constructor <;> omega

theorem pythonSetProbeRun_indices (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash state answer positions rounds comparisons) :
    state.index < 2 ^ tableBits → ∀ position, position ∈ positions → position < 2 ^ tableBits := by
  induction run with
  | @found state answer hit =>
    intro inside position present
    exact pythonSetProbeWindow_indices _ _ inside position (pythonSetProbeScan_subset table query identity hash _ present)
  | @next state answer positions rounds comparisons missing tail ih =>
    intro inside position present
    rcases List.mem_append.mp present with current | later
    · exact pythonSetProbeWindow_indices _ _ inside position (pythonSetProbeScan_subset table query identity hash _ current)
    · exact ih (pythonSetProbeAdvance_inside wordBits tableBits state) position later

end LNF
