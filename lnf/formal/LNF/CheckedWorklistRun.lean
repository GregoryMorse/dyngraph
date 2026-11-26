module

public import LNF.WorklistTrace

public section

/-! All legal pop orders of the checked set worklist. The rejected key is
retained in the pop trace. Executions are inductively generated from literal
stop/pop/check rules, not supplied as a wanted output or cost certificate. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive CheckedWorklistRun (step : V → V → Bool) (check : V → Bool) :
    List V → (V → Bool) → List V → Option (List V) → Prop where
  | stop {remaining : List V} {pending : V → Bool} :
      (∀ key, key ∈ remaining → pending key = false) →
      CheckedWorklistRun step check remaining pending [] (some [])
  | reject {remaining : List V} {pending : V → Bool} {node : V} :
      node ∈ remaining → pending node = true → check node = false →
      CheckedWorklistRun step check remaining pending [node] none
  | pop {remaining : List V} {pending : V → Bool} {node : V}
      {pops : List V} {result : Option (List V)} :
      node ∈ remaining → pending node = true → check node = true →
      CheckedWorklistRun step check (without remaining node) (addPredecessors step pending node) pops result →
      CheckedWorklistRun step check remaining pending (node :: pops) (result.map (List.cons node))

theorem checkedWorklistTrace_has_run (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    CheckedWorklistRun step check remaining pending
      (checkedWorklistTrace step check remaining pending).1
      (checkedWorklistTrace step check remaining pending).2 := by
  match choice : remaining.filter pending with
  | [] =>
    rw [checkedWorklistTrace, choice]
    apply CheckedWorklistRun.stop
    intro key present
    apply Bool.eq_false_iff.mpr
    intro active
    have included := List.mem_filter.mpr ⟨present, active⟩
    rw [choice] at included
    exact List.not_mem_nil included
  | node :: rest =>
    have active : node ∈ remaining.filter pending := by rw [choice]; exact List.mem_cons_self
    have head := List.mem_filter.mp active
    rw [checkedWorklistTrace, choice]
    by_cases passed : check node = true
    · simp only [ite_eq_left passed]
      exact CheckedWorklistRun.pop head.1 head.2 passed
        (checkedWorklistTrace_has_run step check (without remaining node) (addPredecessors step pending node))
    · simp only [ite_eq_right passed]
      exact CheckedWorklistRun.reject head.1 head.2 (Bool.eq_false_iff.mpr passed)
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

theorem checkedWorklistRun_completion {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) :
    ∃ suffix, WorklistRun step remaining pending (pops ++ suffix) := by
  induction run with
  | stop empty => exact ⟨[], WorklistRun.stop empty⟩
  | @reject remaining pending node present active _ =>
    exact ⟨worklist step (without remaining node) (addPredecessors step pending node),
      WorklistRun.pop present active (worklist_has_run _ _ _)⟩
  | pop present active _ _ ih =>
    obtain ⟨suffix, complete⟩ := ih
    exact ⟨suffix, by simpa only [List.cons_append] using WorklistRun.pop present active complete⟩

theorem checkedWorklistRun_single_pop {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) :
    pops.Nodup ∧ pops ⊆ remaining ∧ pops.length ≤ remaining.length := by
  obtain ⟨suffix, complete⟩ := checkedWorklistRun_completion run
  have spec := worklist_run_spec complete
  refine ⟨(List.nodup_append.mp spec.once).1, ?_, ?_⟩
  · intro key included
    exact spec.registered key (List.mem_append_left suffix included)
  · have bound := spec.pops
    rw [List.length_append] at bound
    exact Nat.le_trans (Nat.le_add_right _ _) bound

theorem checkedWorklistRun_step_congr {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) (next : V → V → Bool)
    (consistent : ∀ node, check node = true → ∀ key, step key node = next key node) :
    CheckedWorklistRun next check remaining pending pops result := by
  induction run with
  | stop empty => exact CheckedWorklistRun.stop empty
  | reject present active invalid => exact CheckedWorklistRun.reject present active invalid
  | @pop remaining pending node pops result present active passed _ ih =>
    have updates : addPredecessors step pending node = addPredecessors next pending node := by
      funext key
      simp only [addPredecessors, consistent node passed key]
    rw [updates] at ih
    exact CheckedWorklistRun.pop present active passed ih

/-- Pending bits at previously popped keys are irrelevant. This binds a
physical set-pop/removal to the reference remaining-set representation. -/
theorem checkedWorklistRun_pending_congr {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) (right : V → Bool)
    (same : ∀ key, key ∈ remaining → pending key = right key) :
    CheckedWorklistRun step check remaining right pops result := by
  induction run generalizing right with
  | stop empty =>
    exact CheckedWorklistRun.stop (fun key present => (same key present).symm.trans (empty key present))
  | reject present active invalid =>
    exact CheckedWorklistRun.reject present ((same _ present).symm.trans active) invalid
  | @pop remaining pending node pops result present active passed _ ih =>
    apply CheckedWorklistRun.pop present ((same node present).symm.trans active) passed
    apply ih
    intro key included
    simp only [addPredecessors, same key ((mem_without remaining node key).mp included).1]

theorem checkedWorklistRun_success {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) (body : List V)
    (success : result = some body) :
    pops = body ∧ WorklistRun step remaining pending pops ∧ ∀ key, key ∈ pops → check key = true := by
  induction run generalizing body with
  | stop empty =>
    have same := Option.some.inj success
    subst body
    exact ⟨rfl, WorklistRun.stop empty, fun _ impossible => False.elim (List.not_mem_nil impossible)⟩
  | reject _ _ _ => contradiction
  | @pop remaining pending node pops result present active passed _ ih =>
    cases result with
    | none => simp only [Option.map_none] at success; contradiction
    | some tail =>
      simp only [Option.map_some] at success
      have same := Option.some.inj success
      subst body
      obtain ⟨equal, unchecked, valid⟩ := ih tail rfl
      refine ⟨congrArg (List.cons node) equal, WorklistRun.pop present active unchecked, ?_⟩
      intro key included
      rcases List.mem_cons.mp included with same | later
      · subst key; exact passed
      · exact valid key later

theorem checkedWorklistRun_rejection_invalid {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) (rejected : result = none) :
    ∃ key, key ∈ pops ∧ check key = false := by
  induction run with
  | stop _ => contradiction
  | @reject remaining pending node _ _ invalid => exact ⟨node, List.mem_cons_self, invalid⟩
  | @pop remaining pending node pops result _ _ _ _ ih =>
    cases result with
    | none =>
      obtain ⟨key, included, invalid⟩ := ih rfl
      exact ⟨key, List.mem_cons_of_mem node included, invalid⟩
    | some tail => simp only [Option.map_some] at rejected; contradiction

theorem checkedWorklistRun_sound {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} (registered : ∀ key, key ∈ remaining)
    {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) (key : V) (included : key ∈ pops) :
    PredClosure (fun a b => step a b = true) (fun a => pending a = true) key := by
  obtain ⟨suffix, complete⟩ := checkedWorklistRun_completion run
  exact (worklist_run_exact_registered registered complete key).mp (List.mem_append_left suffix included)

theorem checkedWorklistRun_success_exact_registered {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} (registered : ∀ key, key ∈ remaining)
    {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) (body : List V)
    (success : result = some body) (key : V) :
    key ∈ body ↔ PredClosure (fun a b => step a b = true) (fun a => pending a = true) key := by
  obtain ⟨same, unchecked, _⟩ := checkedWorklistRun_success run body success
  rw [← same]
  exact worklist_run_exact_registered registered unchecked key

theorem checkedWorklistRun_acceptance {step : V → V → Bool} {check : V → Bool}
    {remaining : List V} (registered : ∀ key, key ∈ remaining)
    {pending : V → Bool} {pops : List V} {result : Option (List V)}
    (run : CheckedWorklistRun step check remaining pending pops result) :
    result.isSome = (checkedWorklist step check remaining pending).isSome := by
  cases result with
  | none =>
    obtain ⟨key, included, invalid⟩ := checkedWorklistRun_rejection_invalid run rfl
    have reachable := checkedWorklistRun_sound registered run key included
    have member := (worklist_exact_registered step remaining registered pending key).mpr reachable
    have rejected := (checkedWorklist_rejection step check remaining pending).mpr ⟨key, member, invalid⟩
    rw [rejected]
  | some body =>
    obtain ⟨_, unchecked, valid⟩ := checkedWorklistRun_success run body rfl
    have all : (worklist step remaining pending).all check = true := by
      apply List.all_eq_true.mpr
      intro key included
      have closure := (worklist_exact_registered step remaining registered pending key).mp included
      exact valid key ((worklist_run_exact_registered registered unchecked key).mpr closure)
    rw [checkedWorklist_deferred, ite_eq_left all]
    rfl

end LNF
