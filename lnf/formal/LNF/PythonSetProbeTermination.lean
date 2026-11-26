module

public import LNF.PythonSetProbePeriod
public import LNF.PythonSetProbe

public section

/-! Derive literal frozen-key lookup termination from ordinary power-of-two
word/table bounds and an unused slot. Exact period coverage binds to the
SAME wrapped probe states; earlier hits are retained. No supplied accepted
lookup, full-period property or desired round/cost quota is a premise. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem pythonSetProbeStates_add (wordBits tableBits : Nat) (initial : PythonSetProbeState) (first second : Nat) :
    pythonSetProbeStates wordBits tableBits initial (first + second) =
      pythonSetProbeStates wordBits tableBits (pythonSetProbeStates wordBits tableBits initial first) second := by
  induction second with
  | zero => simp only [Nat.add_zero, pythonSetProbeStates]
  | succ second ih => rw [← Nat.add_assoc, pythonSetProbeStates, ih, pythonSetProbeStates]

theorem pythonSetProbeStates_shift (wordBits tableBits : Nat) (initial : PythonSetProbeState) (steps : Nat) :
    pythonSetProbeStates wordBits tableBits initial (steps + 1) =
      pythonSetProbeStates wordBits tableBits (pythonSetProbeAdvance wordBits tableBits initial) steps := by
  have split := pythonSetProbeStates_add wordBits tableBits initial 1 steps
  simpa only [Nat.add_comm, pythonSetProbeStates] using split

theorem pythonSetProbeStates_inside (wordBits tableBits : Nat) (initial : PythonSetProbeState)
    (inside : initial.index < 2 ^ tableBits) (steps : Nat) :
    (pythonSetProbeStates wordBits tableBits initial steps).index < 2 ^ tableBits := by
  cases steps with
  | zero => exact inside
  | succ steps => exact pythonSetProbeAdvance_inside wordBits tableBits _

theorem pythonSetProbeStates_affine (wordBits tableBits : Nat) (fits : tableBits ≤ wordBits) (initial : PythonSetProbeState)
    (inside : initial.index < 2 ^ tableBits) (zero : initial.perturb = 0) (steps : Nat) :
    (pythonSetProbeStates wordBits tableBits initial steps).index = pythonSetAffineResidue tableBits initial.index steps := by
  induction steps with
  | zero => exact (Nat.mod_eq_of_lt inside).symm
  | succ steps ih =>
    have perturb : (pythonSetProbeStates wordBits tableBits initial steps).perturb = 0 := by
      rw [pythonSetProbeStates_perturb, zero]
      simp
    rw [pythonSetProbeStates, (pythonSetProbeAdvance_zero wordBits tableBits fits _ perturb).1, ih]
    change ((pythonSetAffineWalk initial.index steps % 2 ^ tableBits) * 5 + 1) % 2 ^ tableBits =
      (5 * pythonSetAffineWalk initial.index steps + 1) % 2 ^ tableBits
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mul_comm]

theorem pythonSetProbeStates_covers (tableBits : Nat) (fits : tableBits ≤ 64) (initial : PythonSetProbeState)
    (inside : initial.index < 2 ^ tableBits) (word : initial.perturb < 2 ^ 64)
    (position : Nat) (slot : position < 2 ^ tableBits) :
    ∃ steps, steps < 13 + 2 ^ tableBits ∧ (pythonSetProbeStates 64 tableBits initial steps).index = position := by
  let warm := pythonSetProbeStates 64 tableBits initial 13
  have warmInside := pythonSetProbeStates_inside 64 tableBits initial inside 13
  have warmZero := pythonSetProbeStates_thirteen tableBits initial word
  obtain ⟨offset, bound, same⟩ := pythonSetAffineResidue_covers tableBits warm.index position slot
  refine ⟨13 + offset, by omega, ?_⟩
  rw [pythonSetProbeStates_add]
  exact (pythonSetProbeStates_affine 64 tableBits fits warm warmInside warmZero offset).trans same

theorem pythonSetProbeWindow_head (capacity index : Nat) :
    ∃ rest, pythonSetProbeWindow capacity index = index :: rest := by
  unfold pythonSetProbeWindow
  split
  · refine ⟨(List.range' 1 9).map (fun offset => index + offset), ?_⟩
    rw [List.range_eq_range', List.range'_succ, List.map_cons, Nat.add_zero]
  · exact ⟨[], rfl⟩

theorem pythonSetProbeScan_at_empty (table : Nat → PythonSetProbeEntry V) (query : V) (identity : Nat) (hash : Int)
    (capacity index : Nat) (empty : table index = .empty) :
    (pythonSetProbeScan table query identity hash (pythonSetProbeWindow capacity index)).1 = some (index, false) := by
  obtain ⟨rest, head⟩ := pythonSetProbeWindow_head capacity index
  rw [head, pythonSetProbeScan, empty]
  rfl

theorem pythonSetProbeRun_until_hit (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int)
    {initial : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash initial answer positions rounds comparisons) :
    ∀ steps, (pythonSetProbeScan table query identity hash
      (pythonSetProbeWindow (2 ^ tableBits) (pythonSetProbeStates wordBits tableBits initial steps).index)).1 ≠ none →
      rounds ≤ steps + 1 := by
  induction run with
  | found => intro steps _; omega
  | @next initial answer positions rounds comparisons missing tail ih =>
    intro steps hit
    cases steps with
    | zero => exact False.elim (hit missing)
    | succ steps =>
      rw [pythonSetProbeStates_shift] at hit
      have bound := ih steps hit
      omega

theorem pythonSetProbeRun_exists_before_hit (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int) (initial : PythonSetProbeState) (steps : Nat)
    (hit : (pythonSetProbeScan table query identity hash
      (pythonSetProbeWindow (2 ^ tableBits) (pythonSetProbeStates wordBits tableBits initial steps).index)).1 ≠ none) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun table wordBits tableBits query identity hash initial answer positions rounds comparisons ∧ rounds ≤ steps + 1 := by
  induction steps generalizing initial with
  | zero =>
    cases current : (pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) initial.index)).1 with
    | none => exact False.elim (hit current)
    | some answer => exact ⟨answer, _, 1, _, .found current, Nat.le_refl _⟩
  | succ steps ih =>
    cases current : (pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) initial.index)).1 with
    | some answer => exact ⟨answer, _, 1, _, .found current, by omega⟩
    | none =>
      rw [pythonSetProbeStates_shift] at hit
      obtain ⟨answer, positions, rounds, comparisons, tail, bound⟩ := ih (pythonSetProbeAdvance wordBits tableBits initial) hit
      exact ⟨answer, _, rounds + 1, _, .next current tail, by omega⟩

theorem pythonSetProbe_hit_before_budget (table : Nat → PythonSetProbeEntry V) (tableBits : Nat) (fits : tableBits ≤ 64)
    (query : V) (identity : Nat) (hash : Int) (initial : PythonSetProbeState)
    (inside : initial.index < 2 ^ tableBits) (word : initial.perturb < 2 ^ 64)
    (virgin : ∃ position, position < 2 ^ tableBits ∧ table position = .empty) :
    ∃ steps, steps < 13 + 2 ^ tableBits ∧ (pythonSetProbeScan table query identity hash
      (pythonSetProbeWindow (2 ^ tableBits) (pythonSetProbeStates 64 tableBits initial steps).index)).1 ≠ none := by
  obtain ⟨position, bound, empty⟩ := virgin
  obtain ⟨steps, within, same⟩ := pythonSetProbeStates_covers tableBits fits initial inside word position bound
  refine ⟨steps, within, ?_⟩
  rw [same, pythonSetProbeScan_at_empty table query identity hash _ _ empty]
  simp

theorem pythonSetProbeRun_bounded (table : Nat → PythonSetProbeEntry V) (tableBits : Nat) (fits : tableBits ≤ 64)
    (query : V) (identity : Nat) (hash : Int) (initial : PythonSetProbeState)
    (inside : initial.index < 2 ^ tableBits) (word : initial.perturb < 2 ^ 64)
    (virgin : ∃ position, position < 2 ^ tableBits ∧ table position = .empty)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table 64 tableBits query identity hash initial answer positions rounds comparisons) :
    rounds ≤ 13 + 2 ^ tableBits ∧ positions.length ≤ 10 * (13 + 2 ^ tableBits) ∧ comparisons ≤ positions.length := by
  obtain ⟨steps, within, hit⟩ := pythonSetProbe_hit_before_budget table tableBits fits query identity hash initial inside word virgin
  have roundsBound := pythonSetProbeRun_until_hit table 64 tableBits query identity hash run steps hit
  have bound : rounds ≤ 13 + 2 ^ tableBits := by omega
  have work := pythonSetProbeRun_work table 64 tableBits query identity hash run
  exact ⟨bound, Nat.le_trans work.1 (Nat.mul_le_mul_left 10 bound), work.2⟩

theorem pythonSetProbeRun_exists_bounded (table : Nat → PythonSetProbeEntry V) (tableBits : Nat) (fits : tableBits ≤ 64)
    (query : V) (identity : Nat) (hash : Int) (initial : PythonSetProbeState)
    (inside : initial.index < 2 ^ tableBits) (word : initial.perturb < 2 ^ 64)
    (virgin : ∃ position, position < 2 ^ tableBits ∧ table position = .empty) :
    ∃ answer positions rounds comparisons,
      PythonSetProbeRun table 64 tableBits query identity hash initial answer positions rounds comparisons ∧
      rounds ≤ 13 + 2 ^ tableBits ∧ positions.length ≤ 10 * (13 + 2 ^ tableBits) ∧ comparisons ≤ positions.length := by
  obtain ⟨steps, within, hit⟩ := pythonSetProbe_hit_before_budget table tableBits fits query identity hash initial inside word virgin
  obtain ⟨answer, positions, rounds, comparisons, run, _⟩ := pythonSetProbeRun_exists_before_hit table 64 tableBits query identity hash initial steps hit
  exact ⟨answer, positions, rounds, comparisons, run,
    pythonSetProbeRun_bounded table tableBits fits query identity hash initial inside word virgin run⟩

theorem pythonSetProbeTest_unused (query : V) (identity : Nat) (hash : Int) (entry : PythonSetProbeEntry V) :
    (pythonSetProbeTest query identity hash entry).1 = some false ↔ entry = .empty := by
  cases entry with
  | empty | dummy => simp [pythonSetProbeTest]
  | active key pointer cached =>
    by_cases matching : cached = hash <;> by_cases identical : pointer = identity <;> by_cases equal : key = query <;>
      simp [pythonSetProbeTest, matching, identical, equal]

theorem pythonSetProbeTest_found (query : V) (identity : Nat) (hash : Int) (entry : PythonSetProbeEntry V) :
    (pythonSetProbeTest query identity hash entry).1 = some true ↔
      ∃ key pointer cached, entry = .active key pointer cached ∧ cached = hash ∧ (pointer = identity ∨ key = query) := by
  constructor
  · intro found
    cases entry with
    | empty | dummy => simp [pythonSetProbeTest] at found
    | active key pointer cached =>
      by_cases matching : cached = hash
      · by_cases identical : pointer = identity
        · exact ⟨key, pointer, cached, rfl, matching, Or.inl identical⟩
        · have equal : key = query := by
            by_cases equal : key = query
            · exact equal
            · simp [pythonSetProbeTest, matching, identical, equal] at found
          exact ⟨key, pointer, cached, rfl, matching, Or.inr equal⟩
      · simp [pythonSetProbeTest, matching] at found
  · rintro ⟨key, pointer, cached, rfl, matching, identical | equal⟩
    · simp [pythonSetProbeTest, matching, identical]
    · by_cases identical : pointer = identity <;> simp [pythonSetProbeTest, matching, identical, equal]

theorem pythonSetProbeRun_terminal (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (query : V) (identity : Nat) (hash : Int)
    {initial : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash initial answer positions rounds comparisons) :
    ∃ before, positions = before ++ [answer.1] ∧ (pythonSetProbeTest query identity hash (table answer.1)).1 = some answer.2 := by
  induction run with
  | @found initial answer hit => exact pythonSetProbeScan_found table query identity hash _ answer hit
  | @next initial answer positions rounds comparisons missing tail ih =>
    obtain ⟨before, same, test⟩ := ih
    refine ⟨(pythonSetProbeScan table query identity hash (pythonSetProbeWindow (2 ^ tableBits) initial.index)).2.1 ++ before, ?_, test⟩
    rw [same, List.append_assoc]

end LNF
