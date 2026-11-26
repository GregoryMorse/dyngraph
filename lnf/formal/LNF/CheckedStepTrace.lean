module

public import LNF.WorklistTrace

public section

/-! A checked collector may replace expansion edges after passed checks.
Its complete observed trace is unchanged. Every rejected trace is an exact
prefix of the corresponding unchecked graph closure enumeration. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem checkedWorklistTrace_checked_step_congr
    (step next : V → V → Bool) (check : V → Bool)
    (consistent : ∀ node, check node = true → ∀ key, step key node = next key node)
    (remaining : List V) (pending : V → Bool) :
    checkedWorklistTrace step check remaining pending =
      checkedWorklistTrace next check remaining pending := by
  match choice : remaining.filter pending with
  | [] =>
    conv => lhs; rw [checkedWorklistTrace, choice]
    conv => rhs; rw [checkedWorklistTrace, choice]
  | node :: rest =>
    conv => lhs; rw [checkedWorklistTrace, choice]
    conv => rhs; rw [checkedWorklistTrace, choice]
    by_cases passes : check node = true
    · simp only [if_pos passes]
      have updates : addPredecessors step pending node = addPredecessors next pending node := by
        funext key
        simp only [addPredecessors, consistent node passes key]
      rw [updates, checkedWorklistTrace_checked_step_congr step next check consistent]
    · simp only [if_neg passes]
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

theorem checkedWorklistTrace_pops_prefix (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    ∃ suffix, (checkedWorklistTrace step check remaining pending).1 ++ suffix =
      worklist step remaining pending := by
  match choice : remaining.filter pending with
  | [] =>
    rw [checkedWorklistTrace, choice, worklist_empty step remaining pending choice]
    exact ⟨[], rfl⟩
  | node :: rest =>
    rw [checkedWorklistTrace, choice, worklist_pop step remaining pending node rest choice]
    by_cases passes : check node = true
    · simp only [if_pos passes]
      obtain ⟨suffix, equal⟩ := checkedWorklistTrace_pops_prefix step check
        (without remaining node) (addPredecessors step pending node)
      exact ⟨suffix, by simpa only [List.cons_append] using congrArg (List.cons node) equal⟩
    · simp only [if_neg passes]
      exact ⟨worklist step (without remaining node) (addPredecessors step pending node), rfl⟩
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

end LNF
