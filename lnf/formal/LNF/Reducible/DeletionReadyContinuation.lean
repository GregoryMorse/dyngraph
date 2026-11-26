module

public import LNF.Reducible.DeletionFixedDriver
import LNF.Reducible.DeletionSweepGroups

public section

/-! A continuation whose pending keys already have current natural returns.
The literal first sweep clears all pending keys and preserves the map;
subsequent ascent is impossible. This is a bridge for repaired callers. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Completed first sweeps clear every pending key known current-natural. -/
theorem deletionInitialSweepRun_current_pending_empty (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (natural : ∀ key, key ∈ remaining → NaturalMembers I head key)
    {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I query head head (initializeDeletionSweep I query head head headers [] remaining) final n)
    (empty : final.queue = []) : final.remaining = [] := by
  cases pending : final.remaining with
  | nil => rfl
  | cons key rest =>
      have present : key ∈ final.remaining := by rw [pending]; exact List.mem_cons_self
      obtain ⟨original, lost⟩ := (deletionInitialSweepRun_remaining_exact I valid registered query head headers proper strict
        entries backs queries remaining guarded run empty key).mp present
      exact False.elim (lost (natural key original))

/-- After a failed first shortcut, current-natural pending keys force a
first-iteration finish: the entire header map is preserved and pending is
empty, for every actual sweep/pop order. -/
theorem deletionAscentRun_current_pending_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (query : V → V) (head : V)
    (headers : V → Option V) (proper : ∀ v p, headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (strict : StrictHeaders I.jungle headers) (entries : FamilyEntries I headers)
    (backs : SaturatedBackMembers I headers)
    (queries : ∀ v, query v = findLoopHead I.jungle headers strict v head)
    (remaining : List V) (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (natural : ∀ key, key ∈ remaining → NaturalMembers I head key)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining))
    {result : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I query head head (initializeDeletionSweep I query head head headers [] remaining) result iterations pops) :
    result.state.headers = headers ∧ result.state.remaining = [] := by
  have clear {final : DeletionSweepState V} {n : Nat}
      (sweep : DeletionSweepRun I query head head (initializeDeletionSweep I query head head headers [] remaining) final n)
      (empty : final.queue = []) : final.remaining = [] :=
    deletionInitialSweepRun_current_pending_empty I valid registered query head headers proper strict entries backs queries
      remaining guarded natural sweep empty
  have frame {final : DeletionSweepState V} {n : Nat}
      (sweep : DeletionSweepRun I query head head (initializeDeletionSweep I query head head headers [] remaining) final n)
      (empty : final.queue = []) : final.headers = headers :=
    deletionInitialSweepRun_headers_frame I query head headers remaining
      (initializeDeletionSweep_shape I query head head headers [] remaining proper (by simp)) sweep empty
  cases run with
  | shortcut level state stop => exact False.elim (notStop stop)
  | finish_none notShortcut sweep empty next => exact ⟨frame sweep empty, clear sweep empty⟩
  | finish_empty notShortcut sweep empty next pendingEmpty => exact ⟨frame sweep empty, pendingEmpty⟩
  | ascend notShortcut sweep empty next pendingNonempty tail => exact False.elim (pendingNonempty (clear sweep empty))

/-- The normal continuation makes no state change when every guarded
pending key already has a current natural return. Demotion is ruled out by
an actual surviving seed; empty residual release is executed literally. -/
theorem executeSourceDeletionMaintainedNormal_current_pending_eq (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) (nonempty : remaining ≠ [])
    (entries : FamilyEntries I state.headers) (backs : SaturatedBackMembers I state.headers)
    (natural : ∀ key, key ∈ remaining → NaturalMembers I head key)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I
      (fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head)
      head head state.headers [] remaining)) :
    executeSourceDeletionMaintainedNormal I registered head state remaining proper guarded notStop = state := by
  let strict := deletionAscent_initial_strict I.jungle state.headers proper
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape I query head state.headers remaining proper guarded
  let ascent := executeDeletionAscent I registered query head head initial shape
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  obtain ⟨headers, pending⟩ := deletionAscentRun_current_pending_frame I valid registered query head state.headers proper strict
    entries backs (fun _ => rfl) remaining guarded natural notStop run
  have queueEmpty : (deletionReleaseStateOfSweep ascent.state).queue = [] := pending
  have released := executeDeletionRelease_empty I registered query head ascent.destination ascent.state.body
    (executeDeletionAscent_release_destination I registered query head head initial shape)
    (executeDeletionAscent_release_different I registered query head initial shape notStop)
    (deletionReleaseStateOfSweep ascent.state)
    (executeDeletionAscent_release_shape I registered query head head initial shape) queueEmpty
  have finalHeaders : (executeDeletionAscentRelease I registered query head initial shape notStop).headers = state.headers := by
    unfold executeDeletionAscentRelease
    dsimp only
    rw [released]
    exact headers
  have seedNonempty : initial.queue ≠ [] := by
    intro noSeeds
    have absent := (deletionInitialSweepSeeds_empty_iff I valid registered query head state.headers proper strict
      entries backs (fun _ => rfl)).mp noSeeds
    cases original : remaining with
    | nil => exact nonempty original
    | cons key rest =>
        have present : key ∈ remaining := by rw [original]; exact List.mem_cons_self
        exact absent key (natural key present)
  have demoted : applyDeletionDissolutionFromScan I head state initial.queue = state := by
    rw [applyDeletionDissolutionFromScan, if_neg (fun test => seedNonempty test.1)]
  change { (applyDeletionDissolutionFromScan I head state initial.queue) with headers :=
    (executeDeletionAscentRelease I registered query head initial shape notStop).headers } = state
  rw [demoted, finalHeaders]

/-- Both first-shortcut outcomes preserve the whole maintained state for
current-natural guarded pending keys. No shortcut result is supplied. -/
theorem executeSourceDeletionMaintainedFixedNormal_current_pending_eq (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ v p, state.headers v = some p → I.jungle.Anc p v ∧ p ≠ v)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head) (nonempty : remaining ≠ [])
    (entries : FamilyEntries I state.headers) (backs : SaturatedBackMembers I state.headers)
    (natural : ∀ key, key ∈ remaining → NaturalMembers I head key) :
    executeSourceDeletionMaintainedFixedNormal I valid registered head state remaining proper guarded = state := by
  let query := fun v => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) v head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let shape := initializeDeletionAscent_shape I query head state.headers remaining proper guarded
  by_cases stop : DeletionSweepShortcut I.jungle initial
  · obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
    have same := (deletionAscentRun_same_head_iff shape run).mpr stop
    rw [executeSourceDeletionMaintainedFixedNormal_same I valid registered head state remaining proper guarded same]
    exact executeSourceDeletionMaintainedFirstShortcut_eq I valid head state remaining proper guarded nonempty stop
  · rw [executeSourceDeletionMaintainedFixedNormal_different I valid registered head state remaining proper guarded stop]
    exact executeSourceDeletionMaintainedNormal_current_pending_eq I valid registered head state remaining proper guarded nonempty
      entries backs natural stop

end LNF.Reducible
