module

public import LNF.Reducible.DeletionFirstShortcut

public section

/-! Same-head release is a literal finite predecessor traversal, even when
its unchanged h assignment cannot suppress re-enqueues. Every admitted
predecessor has strictly later DFS postorder. A recursive frozen expansion
budget strictly decreases at every actual pop, accounting for duplicates.
This is termination and a budget bound, not the paper's linear cost claim. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionSweepPredKeys_post_increases (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v)
    (query : V → V) (head level : V) (queries : ∀ v, query v = findLoopHead I.jungle original strict v head)
    (headers : V → Option V) (body : List V) {target candidate : V}
    (admitted : candidate ∈ deletionSweepPredKeys I query head level headers body target) :
    I.jungle.post (some target) < I.jungle.post (some candidate) := by
  obtain ⟨_, _, raw, _, edge, different, nonback, lifted⟩ :=
    (deletionSweepPredKeys_mem I query head level headers body target candidate).mp admitted
  have below : I.jungle.Anc candidate raw := by
    rw [← lifted, queries raw]
    exact findLoopHead_result_ancestor I.jungle original strict proper raw head
  rcases deletion_nonback_target_placement I valid below edge different nonback with ⟨inside, nonself⟩ | earlier
  · exact ((proper_ancestor_interval I.jungle nonself).mp inside).2
  · have order := I.jungle.interval_valid (some candidate)
    omega

theorem deletionReleasePop_same_head_headers (I : CollapseInputs V) (query : V → V) (head : V)
    (body : List V) (state : DeletionReleaseState V) (key : V) (headed : state.headers key = some head) :
    (deletionReleasePop I query head (some head) body state key).headers = state.headers := by
  funext vertex
  change deletionHeaderWrite state.headers key (some head) vertex = state.headers vertex
  by_cases same : vertex = key
  · subst vertex
    simp [deletionHeaderWrite, headed]
  · rw [deletionHeaderWrite, if_neg same]

theorem deletionReleaseRun_same_head_headers {I : CollapseInputs V} {query : V → V} {head : V} {body : List V}
    {initial final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionReleaseShape I.jungle head body initial)
    (run : DeletionReleaseRun I query head (some head) body initial final trace) : final.headers = initial.headers := by
  induction run with
  | refl => rfl
  | pop history key queued ih =>
      have currentShape := deletionReleaseRun_shape shape (Or.inr ⟨head, rfl, ancestor_refl I.jungle head⟩) history
      exact (deletionReleasePop_same_head_headers I query head body _ key (currentShape.guarded key queued)).trans ih

/-- Frozen expansion-tree work budget. Later postorder makes every recursive
predecessor call decrease below the virtual-root postorder ceiling. -/
@[expose] def deletionSameHeadBudget (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V) (key : V) : Nat :=
  1 + ((deletionSweepPredKeys I (fun v => findLoopHead I.jungle original strict v head) head head original body key).attach.map
    (fun candidate => deletionSameHeadBudget I valid original strict proper head body candidate.val)).sum
termination_by I.jungle.post none - I.jungle.post (some key)
decreasing_by
  have later := deletionSweepPredKeys_post_increases I valid original strict proper
    (fun v => findLoopHead I.jungle original strict v head) head head (fun _ => rfl) original body candidate.property
  have bounded := ((I.jungle.ancestry_intervals none (some candidate.val)).mp (I.jungle.spans candidate.val)).2
  omega

theorem deletionSameHeadBudget_eq (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V) (key : V) :
    deletionSameHeadBudget I valid original strict proper head body key =
      1 + ((deletionSweepPredKeys I (fun v => findLoopHead I.jungle original strict v head) head head original body key).map
        (deletionSameHeadBudget I valid original strict proper head body)).sum := by
  rw [deletionSameHeadBudget]
  rw [List.map_subtype (fun _ _ => rfl), List.unattach_attach]

theorem deletionQueueWeight_filter_drop (weight : V → Nat) (queue : List V) (key : V) (queued : key ∈ queue) :
    ((queue.filter (fun v => decide (v ≠ key))).map weight).sum + weight key ≤ (queue.map weight).sum := by
  have filteredBound : ∀ xs : List V, ((xs.filter (fun v => decide (v ≠ key))).map weight).sum ≤ (xs.map weight).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons first rest ih =>
        by_cases same : first = key
        · have excluded : decide (first ≠ key) = false := by simp [same]
          simp only [List.filter_cons, excluded, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
        · have included : decide (first ≠ key) = true := by simp [same]
          simp only [List.filter_cons, included, ↓reduceIte, List.map_cons, List.sum_cons]
          omega
  induction queue with
  | nil => exact False.elim (List.not_mem_nil queued)
  | cons first rest ih =>
      by_cases same : first = key
      · subst first
        have excluded : decide (key ≠ key) = false := by simp
        simp only [List.filter_cons, excluded, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        have bound := filteredBound rest
        omega
      · have previous := ih ((List.mem_cons.mp queued).resolve_left (Ne.symm same))
        have included : decide (first ≠ key) = true := by simp [same]
        simp only [List.filter_cons, included, ↓reduceIte, List.map_cons, List.sum_cons]
        omega

@[expose] def deletionSameHeadPotential (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) : Nat :=
  (state.queue.map (deletionSameHeadBudget I valid original strict proper head body)).sum

theorem deletionSameHeadPotential_pop_lt (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) (key : V) (frame : state.headers = original)
    (headed : state.headers key = some head) (queued : key ∈ state.queue) :
    deletionSameHeadPotential I valid original strict proper head body
      (deletionReleasePop I (fun v => findLoopHead I.jungle original strict v head) head (some head) body state key) <
      deletionSameHeadPotential I valid original strict proper head body state := by
  have write : deletionHeaderWrite state.headers key (some head) = original :=
    (deletionReleasePop_same_head_headers I (fun v => findLoopHead I.jungle original strict v head) head body state key headed).trans frame
  have consumed := deletionQueueWeight_filter_drop (deletionSameHeadBudget I valid original strict proper head body) state.queue key queued
  have budget := deletionSameHeadBudget_eq I valid original strict proper head body key
  dsimp only [deletionSameHeadPotential, deletionReleasePop]
  rw [List.map_append, List.sum_append, write]
  omega

def DeletionSameHeadLegalPop (I : CollapseInputs V)
    (original : V → Option V) (strict : StrictHeaders I.jungle original) (head : V) (body : List V)
    (next current : DeletionReleaseState V) : Prop :=
  current.headers = original ∧ DeletionReleaseShape I.jungle head body current ∧
    ∃ key, key ∈ current.queue ∧ next = deletionReleasePop I (fun v => findLoopHead I.jungle original strict v head) head (some head) body current key

theorem deletionSameHeadRelease_wellFounded (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V) :
    WellFounded (DeletionSameHeadLegalPop I original strict head body) := by
  apply Subrelation.wf (r := InvImage Nat.lt (deletionSameHeadPotential I valid original strict proper head body))
  · intro next current legal
    obtain ⟨frame, shape, key, queued, same⟩ := legal
    subst next
    exact deletionSameHeadPotential_pop_lt I valid original strict proper head body current key frame (shape.guarded key queued) queued
  · exact InvImage.wf _ Nat.lt_wfRel.wf

/-- Literal first-element release, with unchanged headers and real frozen
predecessor scans. Its bound is derived; no fuel or expected output is given. -/
@[expose] def executeDeletionReleaseSameHead (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) (frame : state.headers = original)
    (shape : DeletionReleaseShape I.jungle head body state) : DeletionReleaseState V :=
  match choice : state.queue with
  | [] => state
  | key :: _ =>
      have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
      let next := deletionReleasePop I (fun v => findLoopHead I.jungle original strict v head) head (some head) body state key
      have nextFrame : next.headers = original :=
        (deletionReleasePop_same_head_headers I (fun v => findLoopHead I.jungle original strict v head) head body state key (shape.guarded key queued)).trans frame
      executeDeletionReleaseSameHead I valid original strict proper head body next nextFrame
        (deletionReleasePop_shape I _ head (some head) body state key shape (Or.inr ⟨head, rfl, ancestor_refl I.jungle head⟩) queued)
termination_by deletionSameHeadPotential I valid original strict proper head body state
decreasing_by
  have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
  exact deletionSameHeadPotential_pop_lt I valid original strict proper head body state key frame (shape.guarded key queued) queued

theorem executeDeletionReleaseSameHead_empty (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) (frame : state.headers = original)
    (shape : DeletionReleaseShape I.jungle head body state) (empty : state.queue = []) :
    executeDeletionReleaseSameHead I valid original strict proper head body state frame shape = state := by
  rw [executeDeletionReleaseSameHead]
  split
  · rfl
  · rename_i key rest choice
    rw [empty] at choice
    cases choice

theorem executeDeletionReleaseSameHead_pop (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) (frame : state.headers = original)
    (shape : DeletionReleaseShape I.jungle head body state) (key : V) (rest : List V)
    (choice : state.queue = key :: rest) (queued : key ∈ state.queue) :
    executeDeletionReleaseSameHead I valid original strict proper head body state frame shape =
      executeDeletionReleaseSameHead I valid original strict proper head body
        (deletionReleasePop I (fun v => findLoopHead I.jungle original strict v head) head (some head) body state key)
        ((deletionReleasePop_same_head_headers I (fun v => findLoopHead I.jungle original strict v head) head body state key (shape.guarded key queued)).trans frame)
        (deletionReleasePop_shape I _ head (some head) body state key shape (Or.inr ⟨head, rfl, ancestor_refl I.jungle head⟩) queued) := by
  rw [executeDeletionReleaseSameHead]
  split
  · rename_i empty
    rw [choice] at empty
    cases empty
  · rename_i other tail selected
    have same : other = key := (List.cons.inj (selected.symm.trans choice)).1
    subst other
    rfl

theorem executeDeletionReleaseSameHead_run (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) (frame : state.headers = original)
    (shape : DeletionReleaseShape I.jungle head body state) :
    ∃ trace, DeletionReleaseRun I (fun v => findLoopHead I.jungle original strict v head) head (some head) body state
      (executeDeletionReleaseSameHead I valid original strict proper head body state frame shape) trace ∧
      (executeDeletionReleaseSameHead I valid original strict proper head body state frame shape).queue = [] ∧
      trace.length ≤ deletionSameHeadPotential I valid original strict proper head body state := by
  cases choice : state.queue with
  | nil =>
      rw [executeDeletionReleaseSameHead_empty I valid original strict proper head body state frame shape choice]
      exact ⟨[], DeletionReleaseRun.refl state, choice, Nat.zero_le _⟩
  | cons key rest =>
      have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
      rw [executeDeletionReleaseSameHead_pop I valid original strict proper head body state frame shape key rest choice queued]
      obtain ⟨trace, history, empty, bounded⟩ := executeDeletionReleaseSameHead_run I valid original strict proper head body
        (deletionReleasePop I (fun v => findLoopHead I.jungle original strict v head) head (some head) body state key)
        ((deletionReleasePop_same_head_headers I _ head body state key (shape.guarded key queued)).trans frame)
        (deletionReleasePop_shape I _ head (some head) body state key shape (Or.inr ⟨head, rfl, ancestor_refl I.jungle head⟩) queued)
      have decreased := deletionSameHeadPotential_pop_lt I valid original strict proper head body state key frame (shape.guarded key queued) queued
      refine ⟨trace ++ [key], deletionReleaseRun_trans (DeletionReleaseRun.pop (DeletionReleaseRun.refl state) key queued) history, empty, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
termination_by deletionSameHeadPotential I valid original strict proper head body state
decreasing_by
  have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
  exact deletionSameHeadPotential_pop_lt I valid original strict proper head body state key frame (shape.guarded key queued) queued

theorem executeDeletionReleaseSameHead_headers (I : CollapseInputs V) (valid : ValidInput I)
    (original : V → Option V) (strict : StrictHeaders I.jungle original)
    (proper : ∀ v p, original v = some p → I.jungle.Anc p v) (head : V) (body : List V)
    (state : DeletionReleaseState V) (frame : state.headers = original)
    (shape : DeletionReleaseShape I.jungle head body state) :
    (executeDeletionReleaseSameHead I valid original strict proper head body state frame shape).headers = original := by
  obtain ⟨trace, run, empty, bound⟩ := executeDeletionReleaseSameHead_run I valid original strict proper head body state frame shape
  exact (deletionReleaseRun_same_head_headers shape run).trans frame

end LNF.Reducible
