module

public import LNF.Reducible.Rigidity
import LNF.Reducible.State

public section

/-! The source clear/lift walk. It reads only committed old headers and uses
old strict ranks for termination, even though its stopping test uses the
new jungle. Result ancestry and affected-target avoidance are proved outputs. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

abbrev ClearSkip (new : Jungle V) (affected : List V) (v h : V) : Prop :=
  h ∈ affected ∨ ¬ intervalAncestor new h v

/-- The exact while-loop beginning at a committed header, including NONE. -/
@[expose] def clearClimb (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v : V) (current : Option V) : Option V :=
  match current with
  | none => none
  | some h =>
    if ClearSkip new affected v h then
      match _next : headers h with
      | none => none
      | some p => clearClimb old new headers strict affected v (some p)
    else some h
termination_by match current with | none => 0 | some h => old.pre (some h)
decreasing_by exact strict h p _next

theorem clearClimb_none (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v : V) : clearClimb old new headers strict affected v none = none := by
  rw [clearClimb]

theorem clearClimb_keep (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v h : V) (keep : ¬ ClearSkip new affected v h) :
    clearClimb old new headers strict affected v (some h) = some h := by
  rw [clearClimb]
  simp only [if_neg keep]

theorem clearClimb_drop_end (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v h : V) (skip : ClearSkip new affected v h) (terminal : headers h = none) :
    clearClimb old new headers strict affected v (some h) = none := by
  rw [clearClimb]
  simp only [if_pos skip]
  rw [terminal]

theorem clearClimb_drop_step (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v h p : V) (skip : ClearSkip new affected v h) (link : headers h = some p) :
    clearClimb old new headers strict affected v (some h) = clearClimb old new headers strict affected v (some p) := by
  rw [clearClimb]
  simp only [if_pos skip]
  rw [link]

inductive ClearRun (new : Jungle V) (headers : V → Option V) (affected : List V) (v : V) :
    Option V → Option V → List V → Prop where
  | empty : ClearRun new headers affected v none none []
  | keep {h : V} : ¬ ClearSkip new affected v h → ClearRun new headers affected v (some h) (some h) []
  | drop {h : V} {result : Option V} {skipped : List V} : ClearSkip new affected v h →
      ClearRun new headers affected v (headers h) result skipped →
      ClearRun new headers affected v (some h) result (h :: skipped)

theorem clearClimb_run (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v : V) (current : Option V) :
    ∃ skipped, ClearRun new headers affected v current (clearClimb old new headers strict affected v current) skipped := by
  cases current with
  | none => exact ⟨[], by rw [clearClimb_none]; exact ClearRun.empty⟩
  | some h =>
    by_cases skip : ClearSkip new affected v h
    · cases link : headers h with
      | none =>
        refine ⟨[h], ?_⟩
        rw [clearClimb_drop_end old new headers strict affected v h skip link]
        apply ClearRun.drop skip
        rw [link]
        exact ClearRun.empty
      | some p =>
        obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected v (some p)
        refine ⟨h :: skipped, ?_⟩
        rw [clearClimb_drop_step old new headers strict affected v h p skip link]
        apply ClearRun.drop skip
        rwa [link]
    · exact ⟨[], by rw [clearClimb_keep old new headers strict affected v h skip]; exact ClearRun.keep skip⟩
termination_by match current with | none => 0 | some h => old.pre (some h)
decreasing_by exact strict h p link

omit [DecidableEq V] in
theorem clearRun_stopped {new : Jungle V} {headers : V → Option V} {affected : List V} {v : V}
    {current result : Option V} {skipped : List V} (run : ClearRun new headers affected v current result skipped) :
    result = none ∨ ∃ h, result = some h ∧ h ∉ affected ∧ intervalAncestor new h v := by
  induction run with
  | empty => exact Or.inl rfl
  | @keep h keep =>
    exact Or.inr ⟨h, rfl, fun included => keep (Or.inl included),
      Classical.byContradiction (fun invalid => keep (Or.inr invalid))⟩
  | drop _ _ ih => exact ih

omit [DecidableEq V] in
theorem clearRun_skipped {new : Jungle V} {headers : V → Option V} {affected : List V} {v : V}
    {current result : Option V} {skipped : List V} (run : ClearRun new headers affected v current result skipped) :
    ∀ h, h ∈ skipped → ClearSkip new affected v h := by
  induction run with
  | empty => intro h impossible; exact False.elim (List.not_mem_nil impossible)
  | keep _ => intro h impossible; exact False.elim (List.not_mem_nil impossible)
  | @drop h result skipped skip previous ih =>
    intro p included
    rcases List.mem_cons.mp included with same | earlier
    · subst p; exact skip
    · exact ih p earlier

omit [DecidableEq V] in
theorem clearRun_real_rank (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v : V) {current result : Option V} {skipped : List V}
    (run : ClearRun new headers affected v current result skipped) (h : V) (real : result = some h) :
    ∃ p, current = some p ∧ old.pre (some h) ≤ old.pre (some p) := by
  induction run with
  | empty => contradiction
  | @keep p _ =>
    have same := Option.some.inj real
    subst h
    exact ⟨p, rfl, Nat.le_refl _⟩
  | @drop p _ _ _ previous ih =>
    obtain ⟨q, link, bound⟩ := ih real
    have decrease := strict p q link
    exact ⟨p, rfl, by omega⟩

@[expose] def clearLift (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v : V) : Option V :=
  clearClimb old new headers strict affected v (headers v)

/-- A nonterminal result is an unaffected proper new ancestor, not just an interval guess. -/
theorem clearLift_good (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (affected : List V) (v h : V) (result : clearLift old new headers strict affected v = some h) :
    h ∉ affected ∧ new.Anc h v ∧ h ≠ v := by
  obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected v (headers v)
  change clearClimb old new headers strict affected v (headers v) = some h at result
  obtain ⟨p, link, bound⟩ := clearRun_real_rank old new headers strict affected v run h result
  have lower := strict v p link
  have different : h ≠ v := by intro same; subst h; omega
  rcases clearRun_stopped run with terminal | ⟨q, same, outside, interval⟩
  · rw [result] at terminal
    contradiction
  · have equal := Option.some.inj (result.symm.trans same)
    subst q
    exact ⟨outside, (ancestor_iff_interval new h v).mpr interval, different⟩

end LNF.Reducible