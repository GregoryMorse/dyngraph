module

public import LNF.PythonSetProbePlacement

public section

/-! Literal set_insert_clean: test only whether each key pointer is NULL,
then use the SAME linear windows and wrapped perturb/index updates. There
are no hash comparisons or equality callbacks in this routine. The erased
probe table below is a proof projection of that NULL test, never a new
physical container or an ordinary-lookup implementation substitution. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u}

@[expose] def pythonSetCleanEntry : PythonSetProbeEntry V → PythonSetProbeEntry Unit
  | .empty => .empty
  | .dummy | .active _ _ _ => .dummy

def pythonSetCleanScan (table : Nat → PythonSetProbeEntry V) : List Nat → Option Nat × List Nat
  | [] => (none, [])
  | position :: rest =>
    match table position with
    | .empty => (some position, [position])
    | .dummy | .active _ _ _ =>
      let tail := pythonSetCleanScan table rest
      (tail.1, position :: tail.2)

theorem pythonSetCleanEntry_empty (entry : PythonSetProbeEntry V) :
    pythonSetCleanEntry entry = .empty ↔ entry = .empty := by cases entry <;> simp [pythonSetCleanEntry]

theorem pythonSetCleanScan_decode (table : Nat → PythonSetProbeEntry V) (window : List Nat) :
    pythonSetProbeScan (fun position => pythonSetCleanEntry (table position)) () 0 0 window =
      ((pythonSetCleanScan table window).1.map (fun position => (position, false)), (pythonSetCleanScan table window).2, 0) := by
  induction window with
  | nil => rfl
  | cons position rest ih =>
    cases current : table position with
    | empty => simp only [pythonSetProbeScan, pythonSetCleanScan, current, pythonSetCleanEntry, pythonSetProbeTest]; rfl
    | dummy | active key identity cached =>
      simp only [pythonSetCleanEntry] at ih
      simp only [pythonSetProbeScan, pythonSetCleanScan, current, pythonSetCleanEntry, pythonSetProbeTest, ih, Nat.zero_add]

inductive PythonSetCleanRun (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat) :
    PythonSetProbeState → Nat → List Nat → Nat → Prop where
  | found {state : PythonSetProbeState} {position : Nat} :
      (pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = some position →
      PythonSetCleanRun table wordBits tableBits state position
        (pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).2 1
  | next {state : PythonSetProbeState} {position : Nat} {positions : List Nat} {rounds : Nat} :
      (pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = none →
      PythonSetCleanRun table wordBits tableBits (pythonSetProbeAdvance wordBits tableBits state) position positions rounds →
      PythonSetCleanRun table wordBits tableBits state position
        ((pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).2 ++ positions) (rounds + 1)

theorem pythonSetCleanRun_to_probe (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    {state : PythonSetProbeState} {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun table wordBits tableBits state position positions rounds) :
    PythonSetProbeRun (fun index => pythonSetCleanEntry (table index)) wordBits tableBits () 0 0 state (position, false) positions rounds 0 := by
  induction run with
  | @found state position hit =>
    have decoded : (pythonSetProbeScan (fun index => pythonSetCleanEntry (table index)) () 0 0
        (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = some (position, false) := by
      rw [pythonSetCleanScan_decode, hit]
      rfl
    simpa only [pythonSetCleanScan_decode] using PythonSetProbeRun.found decoded
  | @next state position positions rounds missing tail ih =>
    have decoded : (pythonSetProbeScan (fun index => pythonSetCleanEntry (table index)) () 0 0
        (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = none := by
      rw [pythonSetCleanScan_decode, missing]
      rfl
    simpa only [pythonSetCleanScan_decode, Nat.zero_add] using PythonSetProbeRun.next decoded ih

theorem pythonSetCleanRun_from_probe (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (fun index => pythonSetCleanEntry (table index)) wordBits tableBits () 0 0 state answer positions rounds comparisons) :
    answer.2 = false ∧ comparisons = 0 ∧ PythonSetCleanRun table wordBits tableBits state answer.1 positions rounds := by
  induction run with
  | @found state answer hit =>
    rw [pythonSetCleanScan_decode] at hit
    cases result : (pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 with
    | none => rw [result] at hit; cases hit
    | some position =>
      have same : (position, false) = answer := Option.some.inj (by simpa only [result, Option.map_some] using hit)
      rw [← same]
      exact ⟨rfl, by rw [pythonSetCleanScan_decode], by simpa only [pythonSetCleanScan_decode] using PythonSetCleanRun.found result⟩
  | @next state answer positions rounds comparisons missing tail ih =>
    rw [pythonSetCleanScan_decode] at missing
    have empty : (pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 = none := by
      cases current : (pythonSetCleanScan table (pythonSetProbeWindow (2 ^ tableBits) state.index)).1 with
      | none => rfl
      | some position => simp only [current, Option.map_some] at missing; cases missing
    exact ⟨ih.1, by rw [pythonSetCleanScan_decode, ih.2.1], by
      simpa only [pythonSetCleanScan_decode] using PythonSetCleanRun.next empty ih.2.2⟩

theorem pythonSetCleanRun_terminal (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    {state : PythonSetProbeState} {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun table wordBits tableBits state position positions rounds) :
    (∃ before, positions = before ++ [position]) ∧ table position = .empty := by
  obtain ⟨before, split, test⟩ := pythonSetProbeRun_terminal _ _ _ _ _ _ (pythonSetCleanRun_to_probe table wordBits tableBits run)
  exact ⟨⟨before, split⟩, (pythonSetCleanEntry_empty _).mp ((pythonSetProbeTest_unused () 0 0 _).mp test)⟩

theorem pythonSetCleanRun_indices (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    {state : PythonSetProbeState} {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun table wordBits tableBits state position positions rounds)
    (inside : state.index < 2 ^ tableBits) : ∀ index, index ∈ positions → index < 2 ^ tableBits :=
  pythonSetProbeRun_indices _ _ _ _ _ _ (pythonSetCleanRun_to_probe table wordBits tableBits run) inside

theorem pythonSetCleanRun_route (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    {state : PythonSetProbeState} {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun table wordBits tableBits state position positions rounds) :
    PythonSetProbeRoute table wordBits tableBits state position := by
  obtain ⟨steps, before, after, split, previous, occupied⟩ :=
    pythonSetProbeRun_unused_route _ _ _ _ _ _ (pythonSetCleanRun_to_probe table wordBits tableBits run) rfl
  refine ⟨steps, before, after, split, ?_, ?_⟩
  · intro earlier bound index present empty
    exact previous earlier bound index present ((pythonSetCleanEntry_empty _).mpr empty)
  · intro index present empty
    exact occupied index present ((pythonSetCleanEntry_empty _).mpr empty)

theorem pythonSetCleanRun_bounded (table : Nat → PythonSetProbeEntry V) (tableBits : Nat) (fits : tableBits ≤ 64)
    (initial : PythonSetProbeState) (inside : initial.index < 2 ^ tableBits) (word : initial.perturb < 2 ^ 64)
    (virgin : ∃ position, position < 2 ^ tableBits ∧ table position = .empty)
    {position : Nat} {positions : List Nat} {rounds : Nat}
    (run : PythonSetCleanRun table 64 tableBits initial position positions rounds) :
    rounds ≤ 13 + 2 ^ tableBits ∧ positions.length ≤ 10 * (13 + 2 ^ tableBits) := by
  have decoded : ∃ position, position < 2 ^ tableBits ∧ pythonSetCleanEntry (table position) = .empty := by
    obtain ⟨position, bound, empty⟩ := virgin
    exact ⟨position, bound, (pythonSetCleanEntry_empty _).mpr empty⟩
  have bounds := pythonSetProbeRun_bounded _ tableBits fits () 0 0 initial inside word decoded
    (pythonSetCleanRun_to_probe table 64 tableBits run)
  exact ⟨bounds.1, bounds.2.1⟩

theorem pythonSetCleanRun_exists (table : Nat → PythonSetProbeEntry V) (tableBits : Nat) (fits : tableBits ≤ 64)
    (initial : PythonSetProbeState) (inside : initial.index < 2 ^ tableBits) (word : initial.perturb < 2 ^ 64)
    (virgin : ∃ position, position < 2 ^ tableBits ∧ table position = .empty) :
    ∃ position positions rounds, PythonSetCleanRun table 64 tableBits initial position positions rounds ∧
      rounds ≤ 13 + 2 ^ tableBits ∧ positions.length ≤ 10 * (13 + 2 ^ tableBits) := by
  have decoded : ∃ position, position < 2 ^ tableBits ∧ pythonSetCleanEntry (table position) = .empty := by
    obtain ⟨position, bound, empty⟩ := virgin
    exact ⟨position, bound, (pythonSetCleanEntry_empty _).mpr empty⟩
  obtain ⟨answer, positions, rounds, comparisons, run, _⟩ := pythonSetProbeRun_exists_bounded _ tableBits fits () 0 0 initial inside word decoded
  have clean := (pythonSetCleanRun_from_probe table 64 tableBits run).2.2
  exact ⟨answer.1, positions, rounds, clean, pythonSetCleanRun_bounded table tableBits fits initial inside word virgin clean⟩

end LNF
