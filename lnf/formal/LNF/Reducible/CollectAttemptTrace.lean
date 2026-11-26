module

public import LNF.WorklistTrace
public import LNF.Reducible.Collect

public section

/-! Actual collection-attempt pops, including partial work before rejection.
Initial seed validation happens before any pop. Subsequent allowed-key
safety uses only checks that the traced execution has already passed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def collectAttemptTrace (I : CollectInputs V) : List V × Option (List V) :=
  if allImplies I.vertices I.seeds I.allowed then
    checkedWorklistTrace (expand I) (checkAt I) I.vertices I.seeds
  else ([], none)

theorem collectAttemptTrace_result (I : CollectInputs V) :
    (collectAttemptTrace I).2 = collectValidate I := by
  unfold collectAttemptTrace collectValidate
  by_cases valid : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos valid]
    exact checkedWorklistTrace_result _ _ _ _
  · simp only [if_neg valid]

theorem collectAttemptTrace_single_pop (I : CollectInputs V) :
    (collectAttemptTrace I).1.Nodup ∧ (collectAttemptTrace I).1 ⊆ I.vertices := by
  unfold collectAttemptTrace
  by_cases valid : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos valid]
    exact checkedWorklistTrace_single_pop _ _ _ _
  · simp [valid]

theorem collectAttemptTrace_success_pops (I : CollectInputs V) {body : List V}
    (success : collectValidate I = some body) : (collectAttemptTrace I).1 = body := by
  have traced : (collectAttemptTrace I).2 = some body := (collectAttemptTrace_result I).trans success
  unfold collectAttemptTrace at traced ⊢
  by_cases valid : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos valid] at traced ⊢
    exact checkedWorklistTrace_success_pops _ _ _ _ traced
  · simp only [if_neg valid] at traced
    contradiction

/-- This includes the first failing pop, whose own membership was validated
before it was enqueued; its invalid predecessor is not asserted allowed. -/
theorem collectAttemptTrace_pops_allowed (I : CollectInputs V)
    (registered : ∀ node, node ∈ I.vertices) :
    ∀ node, node ∈ (collectAttemptTrace I).1 → I.allowed node = true := by
  unfold collectAttemptTrace
  by_cases valid : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos valid]
    apply checkedWorklistTrace_pops_property (expand I) (checkAt I) (fun node => I.allowed node = true)
    · intro node _ seeded
      exact (allImplies_true _ registered _ _).mp valid node seeded
    · intro node key passed expanded
      obtain ⟨source, _, raw, same⟩ :=
        (liftedRead_iff I key node).mp ((expand_iff I key node).mp expanded).1
      have allowed := (allImplies_true _ registered _ _).mp passed source raw
      rwa [same] at allowed
  · simp only [if_neg valid]
    intro node included
    exact False.elim (List.not_mem_nil included)

theorem collectAttemptTrace_pops_exclude_head (I : CollectInputs V)
    (noSelfSeed : I.seeds I.head = false) :
    ∀ node, node ∈ (collectAttemptTrace I).1 → node ≠ I.head := by
  unfold collectAttemptTrace
  by_cases valid : allImplies I.vertices I.seeds I.allowed = true
  · simp only [if_pos valid]
    apply checkedWorklistTrace_pops_property (expand I) (checkAt I) (fun node => node ≠ I.head)
    · intro node _ seeded same
      rw [same, noSelfSeed] at seeded
      contradiction
    · intro node key _ expanded
      exact ((expand_iff I key node).mp expanded).2.1
  · simp only [if_neg valid]
    intro node included
    exact False.elim (List.not_mem_nil included)

end LNF.Reducible
