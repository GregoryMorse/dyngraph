module

public import LNF.PythonSetProbeTermination

public section

/-! Physical no-hole placement for the SAME literal probe windows. A stored
slot is reached along its hash's windows without an earlier virgin entry.
This invariant concerns slot occupancy, not an accepted lookup/output or
cost certificate. Actual missing runs derive placement for their insertion
slot. Writes that do not introduce empty slots preserve existing routes. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def PythonSetProbeRoute (table : Nat → PythonSetProbeEntry V) (wordBits tableBits : Nat)
    (initial : PythonSetProbeState) (position : Nat) : Prop :=
  ∃ steps before after,
    pythonSetProbeWindow (2 ^ tableBits) (pythonSetProbeStates wordBits tableBits initial steps).index =
      before ++ position :: after ∧
    (∀ earlier, earlier < steps → ∀ slot,
      slot ∈ pythonSetProbeWindow (2 ^ tableBits) (pythonSetProbeStates wordBits tableBits initial earlier).index →
      table slot ≠ .empty) ∧
    ∀ slot, slot ∈ before → table slot ≠ .empty

theorem pythonSetProbeScan_none_nonempty (table : Nat → PythonSetProbeEntry V)
    (query : V) (identity : Nat) (hash : Int) (window : List Nat)
    (missing : (pythonSetProbeScan table query identity hash window).1 = none) :
    ∀ position, position ∈ window → table position ≠ .empty := by
  induction window with
  | nil => simp
  | cons position rest ih =>
    cases test : (pythonSetProbeTest query identity hash (table position)).1 with
    | some active => simp only [pythonSetProbeScan, test] at missing; cases missing
    | none =>
      have tail : (pythonSetProbeScan table query identity hash rest).1 = none := by
        simpa only [pythonSetProbeScan, test] using missing
      intro slot present
      rcases List.mem_cons.mp present with rfl | later
      · intro empty
        simp only [empty, pythonSetProbeTest] at test
        cases test
      · exact ih tail slot later

theorem pythonSetProbeScan_no_false (table : Nat → PythonSetProbeEntry V)
    (query : V) (identity : Nat) (hash : Int) (window : List Nat)
    (occupied : ∀ position, position ∈ window → table position ≠ .empty) :
    ∀ position, (pythonSetProbeScan table query identity hash window).1 ≠ some (position, false) := by
  induction window with
  | nil => simp [pythonSetProbeScan]
  | cons slot rest ih =>
    have notFalse : (pythonSetProbeTest query identity hash (table slot)).1 ≠ some false := by
      intro hit
      exact occupied slot List.mem_cons_self ((pythonSetProbeTest_unused query identity hash _).mp hit)
    cases test : (pythonSetProbeTest query identity hash (table slot)).1 with
    | some active =>
      cases active with
      | false => exact False.elim (notFalse test)
      | true => simp [pythonSetProbeScan, test]
    | none =>
      simpa only [pythonSetProbeScan, test] using ih (fun position present => occupied position (List.mem_cons_of_mem _ present))

theorem pythonSetProbeScan_route_hit (table : Nat → PythonSetProbeEntry V)
    (query : V) (identity : Nat) (hash : Int) (before after : List Nat) (position : Nat)
    (occupied : ∀ slot, slot ∈ before → table slot ≠ .empty)
    (hit : (pythonSetProbeTest query identity hash (table position)).1 = some true) :
    ∃ found, (pythonSetProbeScan table query identity hash (before ++ position :: after)).1 = some (found, true) := by
  induction before with
  | nil => exact ⟨position, by simp only [List.nil_append, pythonSetProbeScan, hit]⟩
  | cons slot rest ih =>
    cases test : (pythonSetProbeTest query identity hash (table slot)).1 with
    | some active =>
      cases active with
      | false => exact False.elim (occupied slot List.mem_cons_self ((pythonSetProbeTest_unused query identity hash _).mp test))
      | true => exact ⟨slot, by simp only [List.cons_append, pythonSetProbeScan, test]⟩
    | none =>
      obtain ⟨found, tail⟩ := ih (fun slot present => occupied slot (List.mem_cons_of_mem _ present))
      exact ⟨found, by simpa only [List.cons_append, pythonSetProbeScan, test] using tail⟩

theorem pythonSetProbeScan_unused_route (table : Nat → PythonSetProbeEntry V)
    (query : V) (identity : Nat) (hash : Int) (window : List Nat) (position : Nat)
    (unused : (pythonSetProbeScan table query identity hash window).1 = some (position, false)) :
    ∃ before after, window = before ++ position :: after ∧ ∀ slot, slot ∈ before → table slot ≠ .empty := by
  induction window with
  | nil => cases unused
  | cons slot rest ih =>
    cases test : (pythonSetProbeTest query identity hash (table slot)).1 with
    | some active =>
      have same : (slot, active) = (position, false) := Option.some.inj (by simpa only [pythonSetProbeScan, test] using unused)
      have equal : slot = position := congrArg Prod.fst same
      exact ⟨[], rest, by simp only [List.nil_append, equal], by simp⟩
    | none =>
      have tail : (pythonSetProbeScan table query identity hash rest).1 = some (position, false) := by
        simpa only [pythonSetProbeScan, test] using unused
      obtain ⟨before, after, same, occupied⟩ := ih tail
      refine ⟨slot :: before, after, by rw [same]; rfl, ?_⟩
      intro index present
      rcases List.mem_cons.mp present with rfl | later
      · intro empty
        simp only [empty, pythonSetProbeTest] at test
        cases test
      · exact occupied index later

theorem pythonSetProbeRun_unused_route (table : Nat → PythonSetProbeEntry V)
    (wordBits tableBits : Nat) (query : V) (identity : Nat) (hash : Int)
    {initial : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash initial answer positions rounds comparisons)
    (unused : answer.2 = false) : PythonSetProbeRoute table wordBits tableBits initial answer.1 := by
  induction run with
  | @found initial answer hit =>
    have same : answer = (answer.1, false) := Prod.ext rfl unused
    rw [same] at hit
    obtain ⟨before, after, split, occupied⟩ := pythonSetProbeScan_unused_route table query identity hash _ answer.1 hit
    exact ⟨0, before, after, split, by intro earlier bound; omega, occupied⟩
  | @next initial answer positions rounds comparisons missing tail ih =>
    obtain ⟨steps, before, after, split, previous, occupied⟩ := ih unused
    refine ⟨steps + 1, before, after, by rwa [pythonSetProbeStates_shift], ?_, occupied⟩
    intro earlier bound slot present
    cases earlier with
    | zero => exact pythonSetProbeScan_none_nonempty table query identity hash _ missing slot present
    | succ earlier =>
      rw [pythonSetProbeStates_shift] at present
      exact previous earlier (by omega) slot present

omit [DecidableEq V] in
theorem pythonSetProbeRoute_mono (first second : Nat → PythonSetProbeEntry V)
    (wordBits tableBits : Nat) (initial : PythonSetProbeState) (position : Nat)
    (preserved : ∀ slot, first slot ≠ .empty → second slot ≠ .empty)
    (route : PythonSetProbeRoute first wordBits tableBits initial position) :
    PythonSetProbeRoute second wordBits tableBits initial position := by
  obtain ⟨steps, before, after, split, previous, occupied⟩ := route
  exact ⟨steps, before, after, split,
    fun earlier bound slot present => preserved slot (previous earlier bound slot present),
    fun slot present => preserved slot (occupied slot present)⟩

theorem pythonSetProbeRun_route_no_missing (table : Nat → PythonSetProbeEntry V)
    (wordBits tableBits : Nat) (query : V) (identity : Nat) (hash : Int)
    (position : Nat) (hit : (pythonSetProbeTest query identity hash (table position)).1 = some true)
    {initial : PythonSetProbeState} {answerIndex : Nat} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash initial (answerIndex, false) positions rounds comparisons)
    (route : PythonSetProbeRoute table wordBits tableBits initial position) : False := by
  obtain ⟨steps, before, after, split, previous, occupied⟩ := route
  induction steps generalizing initial positions rounds comparisons with
  | zero =>
    obtain ⟨found, active⟩ := pythonSetProbeScan_route_hit table query identity hash before after position occupied hit
    change pythonSetProbeWindow (2 ^ tableBits) initial.index = _ at split
    rw [← split] at active
    cases run with
    | found returned => rw [active] at returned; cases returned
    | next missing tail => rw [active] at missing; cases missing
  | succ steps ih =>
    cases run with
    | found returned =>
      have nonempty := previous 0 (by omega)
      have impossible := pythonSetProbeScan_no_false table query identity hash _ nonempty answerIndex
      exact impossible returned
    | next missing tail =>
      apply ih tail
      · rwa [pythonSetProbeStates_shift] at split
      · intro earlier bound slot present
        apply previous (earlier + 1) (by omega) slot
        rwa [pythonSetProbeStates_shift]

theorem pythonSetProbeRun_route_hit (table : Nat → PythonSetProbeEntry V)
    (wordBits tableBits : Nat) (query : V) (identity : Nat) (hash : Int)
    (position : Nat) (hit : (pythonSetProbeTest query identity hash (table position)).1 = some true)
    {initial : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun table wordBits tableBits query identity hash initial answer positions rounds comparisons)
    (route : PythonSetProbeRoute table wordBits tableBits initial position) : answer.2 = true := by
  rcases answer with ⟨answerIndex, active⟩
  cases active with
  | true => rfl
  | false => exact False.elim (pythonSetProbeRun_route_no_missing table wordBits tableBits query identity hash position hit run route)

end LNF
