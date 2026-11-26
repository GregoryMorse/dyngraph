module

public import LNF.Worklist

public section

/-! An instrumented execution of the literal checked worklist. The first
projection retains every popped key, including the first rejected key;
the second projection is proved equal to the existing program result.
No completed output or desired cost certificate is an input. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def checkedWorklistTrace (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) : List V × Option (List V) :=
  match _choice : remaining.filter pending with
  | [] => ([], some [])
  | v :: _ =>
    if check v then
      let tail := checkedWorklistTrace step check (without remaining v) (addPredecessors step pending v)
      (v :: tail.1, tail.2.map (fun output => v :: output))
    else ([v], none)
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [_choice]; exact List.mem_cons_self)).1

theorem checkedWorklistTrace_result (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    (checkedWorklistTrace step check remaining pending).2 = checkedWorklist step check remaining pending := by
  match choice : remaining.filter pending with
  | [] => rw [checkedWorklistTrace, checkedWorklist, choice]
  | v :: rest =>
    rw [checkedWorklistTrace, checkedWorklist, choice]
    by_cases passes : check v = true
    · simp only [if_pos passes]
      exact congrArg (fun result => result.map (fun output => v :: output))
        (checkedWorklistTrace_result step check (without remaining v) (addPredecessors step pending v))
    · simp only [if_neg passes]
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

theorem checkedWorklistTrace_pops_sublist (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    (checkedWorklistTrace step check remaining pending).1.Sublist (worklist step remaining pending) := by
  match choice : remaining.filter pending with
  | [] =>
    rw [checkedWorklistTrace, choice, worklist_empty step remaining pending choice]
    exact List.Sublist.refl []
  | v :: rest =>
    rw [checkedWorklistTrace, choice, worklist_pop step remaining pending v rest choice]
    by_cases passes : check v = true
    · simp only [if_pos passes]
      exact List.Sublist.cons_cons v
        (checkedWorklistTrace_pops_sublist step check (without remaining v) (addPredecessors step pending v))
    · simp only [if_neg passes]
      exact List.Sublist.cons_cons v (List.nil_sublist _)
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

theorem checkedWorklistTrace_single_pop (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    (checkedWorklistTrace step check remaining pending).1.Nodup ∧
      (checkedWorklistTrace step check remaining pending).1 ⊆ remaining := by
  have trace := checkedWorklistTrace_pops_sublist step check remaining pending
  have spec := worklist_spec step remaining pending
  exact ⟨spec.once.sublist trace, fun node included => spec.registered node (trace.subset included)⟩

theorem checkedWorklistTrace_success_pops (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) {output : List V}
    (success : (checkedWorklistTrace step check remaining pending).2 = some output) :
    (checkedWorklistTrace step check remaining pending).1 = output := by
  match choice : remaining.filter pending with
  | [] =>
    rw [checkedWorklistTrace, choice] at success ⊢
    exact Option.some.inj success
  | v :: rest =>
    rw [checkedWorklistTrace, choice] at success ⊢
    by_cases passes : check v = true
    · simp only [if_pos passes] at success ⊢
      cases tailResult : (checkedWorklistTrace step check (without remaining v)
          (addPredecessors step pending v)).2 with
      | none => simp only [tailResult, Option.map_none] at success; contradiction
      | some tail =>
        have equal := Option.some.inj (by simpa only [tailResult, Option.map_some] using success)
        rw [checkedWorklistTrace_success_pops step check (without remaining v)
          (addPredecessors step pending v) tailResult]
        exact equal
    · simp only [if_neg passes] at success
      contradiction
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

/-- Only passed checks are used to justify expansion. The failing pop itself
was a valid seed or was enqueued by an earlier passed check. -/
theorem checkedWorklistTrace_pops_property (step : V → V → Bool) (check : V → Bool)
    (property : V → Prop) (remaining : List V) (pending : V → Bool)
    (starts : ∀ node, node ∈ remaining → pending node = true → property node)
    (expands : ∀ node key, check node = true → step key node = true → property key) :
    ∀ node, node ∈ (checkedWorklistTrace step check remaining pending).1 → property node := by
  match choice : remaining.filter pending with
  | [] =>
    rw [checkedWorklistTrace, choice]
    intro node included
    exact False.elim (List.not_mem_nil included)
  | v :: rest =>
    have active : v ∈ remaining.filter pending := by rw [choice]; exact List.mem_cons_self
    have valid := starts v (List.mem_filter.mp active).1 (List.mem_filter.mp active).2
    rw [checkedWorklistTrace, choice]
    by_cases passes : check v = true
    · simp only [if_pos passes]
      intro node included
      rcases List.mem_cons.mp included with same | later
      · subst node; exact valid
      · apply checkedWorklistTrace_pops_property step check property (without remaining v)
          (addPredecessors step pending v) ?_ expands node later
        intro key registered seeded
        have original := (mem_without remaining v key).mp registered
        have source : pending key = true ∨ step key v = true := by
          simpa only [addPredecessors, Bool.or_eq_true] using seeded
        exact source.elim (starts key original.1) (expands v key passes)
    · simp only [if_neg passes]
      intro node included
      have same : node = v := List.mem_singleton.mp included
      subst node
      exact valid
termination_by remaining.length
decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

end LNF
