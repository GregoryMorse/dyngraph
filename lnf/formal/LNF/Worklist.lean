module

public import LNF.Closure

public section

/-! A total finite set-worklist reference program. The list is an enumeration
of the unprocessed set, so duplicates in the enumeration are harmless.
Every pop removes all occurrences of its key before predecessor expansion.
This proves semantics and termination, not the cost of the list representation. -/

set_option autoImplicit false

namespace LNF

universe u
variable {V : Type u} [DecidableEq V]

@[expose] def without (vertices : List V) (v : V) : List V :=
  vertices.filter (fun w => decide (w ≠ v))

theorem mem_without (vertices : List V) (v w : V) :
    w ∈ without vertices v ↔ w ∈ vertices ∧ w ≠ v := by
  simp [without]

theorem without_length_lt (vertices : List V) (v : V) (present : v ∈ vertices) :
    (without vertices v).length < vertices.length := by
  have upper := List.length_filter_le (fun w => decide (w ≠ v)) vertices
  have unequal : (without vertices v).length ≠ vertices.length := by
    intro equal
    have keeps := (List.length_filter_eq_length_iff.mp equal) v present
    simp at keeps
  unfold without at *
  omega

@[expose] def addPredecessors (step : V → V → Bool) (pending : V → Bool) (v : V) : V → Bool :=
  fun w => pending w || step w v

/-- One legal pop, including its pending-set update. The orientation is
next state before current state, as required by well-founded termination. -/
def WorklistPop (step : V → V → Bool)
    (next current : List V × (V → Bool)) : Prop :=
  ∃ v, v ∈ current.1 ∧ current.2 v = true ∧
    next = (without current.1 v, addPredecessors step current.2 v)

/-- Every legal pop decreases the number of unprocessed keys. This covers
arbitrary pop choices without assuming an already completed execution. -/
theorem worklist_pop_wellFounded (step : V → V → Bool) :
    WellFounded (WorklistPop step) := by
  apply Subrelation.wf (r := InvImage Nat.lt (fun state : List V × (V → Bool) => state.1.length))
  · intro next current legal
    obtain ⟨v, present, _, same⟩ := legal
    subst next
    exact without_length_lt current.1 v present
  · exact InvImage.wf _ Nat.lt_wfRel.wf

@[expose] def worklist (step : V → V → Bool) (remaining : List V) (pending : V → Bool) : List V :=
  match _choice : remaining.filter pending with
  | [] => []
  | v :: _ => v :: worklist step (without remaining v) (addPredecessors step pending v)
termination_by remaining.length
 decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [_choice]; exact List.mem_cons_self)).1

theorem worklist_empty (step : V → V → Bool) (remaining : List V) (pending : V → Bool)
    (empty : remaining.filter pending = []) : worklist step remaining pending = [] := by
  rw [worklist, empty]

theorem worklist_pop (step : V → V → Bool) (remaining : List V) (pending : V → Bool)
    (v : V) (rest : List V) (choice : remaining.filter pending = v :: rest) :
    worklist step remaining pending =
      v :: worklist step (without remaining v) (addPredecessors step pending v) := by
  rw [worklist, choice]

def restrictedStep (step : V → V → Bool) (vertices : List V) (w v : V) : Prop :=
  w ∈ vertices ∧ v ∈ vertices ∧ step w v = true

def registeredSeeds (vertices : List V) (pending : V → Bool) (w : V) : Prop :=
  w ∈ vertices ∧ pending w = true

/-- Any legal pop order, with set insertion and exclusion of already-popped keys. -/
inductive WorklistRun (step : V → V → Bool) : List V → (V → Bool) → List V → Prop where
  | stop {remaining : List V} {pending : V → Bool} :
      (∀ v, v ∈ remaining → pending v = false) → WorklistRun step remaining pending []
  | pop {remaining : List V} {pending : V → Bool} {v : V} {output : List V} :
      v ∈ remaining → pending v = true →
      WorklistRun step (without remaining v) (addPredecessors step pending v) output →
      WorklistRun step remaining pending (v :: output)

structure WorklistSpec (step : V → V → Bool) (remaining : List V)
    (pending : V → Bool) (output : List V) : Prop where
  registered : ∀ w, w ∈ output → w ∈ remaining
  seeds : ∀ w, w ∈ remaining → pending w = true → w ∈ output
  closed : ∀ w v, w ∈ remaining → v ∈ output → step w v = true → w ∈ output
  sound : ∀ w, w ∈ output →
    PredClosure (restrictedStep step remaining) (registeredSeeds remaining pending) w
  once : output.Nodup
  pops : output.length ≤ remaining.length

theorem worklist_run_spec {step : V → V → Bool} {remaining : List V}
    {pending : V → Bool} {output : List V} (execution : WorklistRun step remaining pending output) :
    WorklistSpec step remaining pending output := by
  induction execution with
  | stop empty =>
    refine ⟨?_, ?_, ?_, ?_, by simp, by simp⟩
    · intro w present
      exact False.elim (List.not_mem_nil present)
    · intro w present seed
      rw [empty w present] at seed
      contradiction
    · intro w v _ present _
      exact False.elim (List.not_mem_nil present)
    · intro w present
      exact False.elim (List.not_mem_nil present)
  | @pop remaining pending v output present active _ tailSpec =>
    have head : v ∈ remaining ∧ pending v = true := ⟨present, active⟩
    have headSound : PredClosure (restrictedStep step remaining)
        (registeredSeeds remaining pending) v := PredClosure.seed head
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w present
      rcases List.mem_cons.mp present with same | later
      · subst w; exact head.1
      · exact ((mem_without remaining v w).mp (tailSpec.registered w later)).1
    · intro w present seed
      by_cases same : w = v
      · exact List.mem_cons.mpr (Or.inl same)
      · apply List.mem_cons.mpr
        apply Or.inr
        exact tailSpec.seeds w ((mem_without remaining v w).mpr ⟨present, same⟩)
          (by simp [addPredecessors, seed])
    · intro w u present included edge
      by_cases same : w = v
      · exact List.mem_cons.mpr (Or.inl same)
      · apply List.mem_cons.mpr
        apply Or.inr
        have unseen := (mem_without remaining v w).mpr ⟨present, same⟩
        rcases List.mem_cons.mp included with atHead | later
        · subst u
          exact tailSpec.seeds w unseen (by simp [addPredecessors, edge])
        · exact tailSpec.closed w u unseen later edge
    · intro w present
      rcases List.mem_cons.mp present with same | later
      · subst w; exact headSound
      · apply closure_least (P := PredClosure (restrictedStep step remaining)
          (registeredSeeds remaining pending)) ?_ ?_ (tailSpec.sound w later)
        · intro a seed
          have oldPresent := ((mem_without remaining v a).mp seed.1).1
          have starts : pending a = true ∨ step a v = true := by
            simpa [addPredecessors] using seed.2
          rcases starts with original | predecessor
          · exact PredClosure.seed ⟨oldPresent, original⟩
          · exact PredClosure.pred ⟨oldPresent, head.1, predecessor⟩ headSound
        · intro a b edge included
          exact PredClosure.pred
            ⟨((mem_without remaining v a).mp edge.1).1,
             ((mem_without remaining v b).mp edge.2.1).1, edge.2.2⟩ included
    · apply List.nodup_cons.mpr
      refine ⟨?_, tailSpec.once⟩
      intro occurs
      have absent := ((mem_without remaining v v).mp (tailSpec.registered v occurs)).2
      exact absent rfl
    · have shorter := without_length_lt remaining v head.1
      have bounded := tailSpec.pops
      simp only [List.length_cons]
      omega

theorem worklist_has_run (step : V → V → Bool) (remaining : List V) (pending : V → Bool) :
    WorklistRun step remaining pending (worklist step remaining pending) := by
  match choice : remaining.filter pending with
  | [] =>
    rw [worklist_empty step remaining pending choice]
    apply WorklistRun.stop
    intro v present
    apply Bool.eq_false_iff.mpr
    intro active
    have included : v ∈ remaining.filter pending := List.mem_filter.mpr ⟨present, active⟩
    rw [choice] at included
    exact List.not_mem_nil included
  | v :: rest =>
    have active : v ∈ remaining.filter pending := by rw [choice]; exact List.mem_cons_self
    have head := List.mem_filter.mp active
    rw [worklist_pop step remaining pending v rest choice]
    exact WorklistRun.pop head.1 head.2
      (worklist_has_run step (without remaining v) (addPredecessors step pending v))
termination_by remaining.length
 decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

theorem worklist_spec (step : V → V → Bool) (remaining : List V) (pending : V → Bool) :
    WorklistSpec step remaining pending (worklist step remaining pending) :=
  worklist_run_spec (worklist_has_run step remaining pending)

theorem worklist_exact (step : V → V → Bool) (vertices : List V)
    (pending : V → Bool) (v : V) :
    v ∈ worklist step vertices pending ↔
      PredClosure (restrictedStep step vertices) (registeredSeeds vertices pending) v := by
  have spec := worklist_spec step vertices pending
  constructor
  · exact spec.sound v
  · apply closure_least
    · intro w seed
      exact spec.seeds w seed.1 seed.2
    · intro w u edge included
      exact spec.closed w u edge.1 included edge.2.2

theorem worklist_exact_registered (step : V → V → Bool) (vertices : List V)
    (registered : ∀ v, v ∈ vertices) (pending : V → Bool) (v : V) :
    v ∈ worklist step vertices pending ↔
      PredClosure (fun w u => step w u = true) (fun w => pending w = true) v := by
  have spec := worklist_spec step vertices pending
  constructor
  · intro present
    exact closure_mono (fun _ _ e => e.2.2) (fun _ s => s.2) (spec.sound v present)
  · apply closure_least
    · intro w seed
      exact spec.seeds w (registered w) seed
    · intro w u edge included
      exact spec.closed w u (registered w) included edge

theorem worklist_enumeration_independent (step : V → V → Bool) (left right : List V)
    (leftRegistered : ∀ v, v ∈ left) (rightRegistered : ∀ v, v ∈ right)
    (pending : V → Bool) (v : V) :
    v ∈ worklist step left pending ↔ v ∈ worklist step right pending := by
  rw [worklist_exact_registered step left leftRegistered,
      worklist_exact_registered step right rightRegistered]

/-- All legal set-worklist executions compute the same closure. -/
theorem worklist_run_exact_registered {step : V → V → Bool} {vertices : List V}
    (registered : ∀ v, v ∈ vertices) {pending : V → Bool} {output : List V}
    (execution : WorklistRun step vertices pending output) (v : V) :
    v ∈ output ↔ PredClosure (fun w u => step w u = true) (fun w => pending w = true) v := by
  have spec := worklist_run_spec execution
  constructor
  · intro present
    exact closure_mono (fun _ _ e => e.2.2) (fun _ s => s.2) (spec.sound v present)
  · apply closure_least
    · intro w seed
      exact spec.seeds w (registered w) seed
    · intro w u edge included
      exact spec.closed w u (registered w) included edge

theorem worklist_pop_order_independent {step : V → V → Bool} {vertices : List V}
    (registered : ∀ v, v ∈ vertices) {pending : V → Bool} {left right : List V}
    (leftRun : WorklistRun step vertices pending left)
    (rightRun : WorklistRun step vertices pending right) (v : V) :
    v ∈ left ↔ v ∈ right := by
  rw [worklist_run_exact_registered registered leftRun,
      worklist_run_exact_registered registered rightRun]

/-- The same loop with a read-only check before each predecessor expansion. -/
@[expose] def checkedWorklist (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) : Option (List V) :=
  match _choice : remaining.filter pending with
  | [] => some []
  | v :: _ =>
    if check v then
      (checkedWorklist step check (without remaining v) (addPredecessors step pending v)).map
        (fun output => v :: output)
    else none
termination_by remaining.length
 decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [_choice]; exact List.mem_cons_self)).1

/-- Early rejection is equivalent to checking the whole least closure.
No tentative writes take place during either collection. -/
theorem checkedWorklist_deferred (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    checkedWorklist step check remaining pending =
      if (worklist step remaining pending).all check
      then some (worklist step remaining pending) else none := by
  match choice : remaining.filter pending with
  | [] =>
    rw [checkedWorklist, choice, worklist_empty step remaining pending choice]
    simp
  | v :: rest =>
    rw [checkedWorklist, choice, worklist_pop step remaining pending v rest choice]
    have tailResult := checkedWorklist_deferred step check
      (without remaining v) (addPredecessors step pending v)
    simp only [List.all_cons]
    rw [tailResult]
    by_cases valid : check v = true <;>
      by_cases complete : (worklist step (without remaining v)
        (addPredecessors step pending v)).all check = true <;>
      simp [valid, complete]
termination_by remaining.length
 decreasing_by
  apply without_length_lt
  exact (List.mem_filter.mp (by rw [choice]; exact List.mem_cons_self)).1

theorem checkedWorklist_success (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) (output : List V) :
    checkedWorklist step check remaining pending = some output ↔
      output = worklist step remaining pending ∧ ∀ v, v ∈ output → check v = true := by
  rw [checkedWorklist_deferred]
  by_cases passes : (worklist step remaining pending).all check = true
  · rw [if_pos passes]
    constructor
    · intro equal
      have same := Option.some.inj equal
      refine ⟨same.symm, ?_⟩
      rw [← same]
      exact List.all_eq_true.mp passes
    · intro result
      rw [result.1]
  · rw [if_neg passes]
    constructor
    · intro impossible
      contradiction
    · intro result
      have allValid := List.all_eq_true.mpr result.2
      rw [result.1] at allValid
      exact False.elim (passes allValid)

theorem checkedWorklist_rejection (step : V → V → Bool) (check : V → Bool)
    (remaining : List V) (pending : V → Bool) :
    checkedWorklist step check remaining pending = none ↔
      ∃ v, v ∈ worklist step remaining pending ∧ check v = false := by
  rw [checkedWorklist_deferred]
  cases passes : (worklist step remaining pending).all check with
  | true =>
    simp only [ite_true, Option.some_ne_none, false_iff]
    rintro ⟨v, present, invalid⟩
    have valid := (List.all_eq_true.mp passes) v present
    rw [invalid] at valid
    contradiction
  | false =>
    simp only [Bool.false_eq_true, ite_false, true_iff]
    obtain ⟨v, present, invalid⟩ := List.all_eq_false.mp passes
    exact ⟨v, present, Bool.eq_false_iff.mpr invalid⟩

end LNF
