module

public import LNF.Reducible.DeletionRootRelease

public section

/-! Bind all current root families and immediate headers to the literal
source selector, frozen helper, initial surviving-back scan, outer loop and
release. Old metadata supplies guards; neither a completed source run nor a
correct current oracle or output forest is an input. Types/counts and other
containing levels remain separate full-caller obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual total normal-branch execution at a computed root header has
exactly ALL current natural families and the fresh collapse header map.
This covers any permitted source pop order through the run lemmas; the
function itself performs its literal first-element source order. -/
theorem executeSourceDeletionNormal_common_root_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (root : state.headers head = none) (outside : ¬ I.jungle.Anc source target)
    (notTree : ¬ I.jungle.realTreeEdge source target)
    (notStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
        [findLoopHead I.jungle state.headers strict source head])) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let guarded : ∀ key, key ∈ [findLoopHead I.jungle state.headers strict source head] → state.headers key = some head := by
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact nearestCommonHeader_guard_of_outside I.jungle state.headers strict
        (fun v p link => (proper v p link).1) source target head outside found
    let final := executeSourceDeletionNormal current registered head state.headers
      [findLoopHead I.jungle state.headers strict source head] proper guarded notStop
    final.queue = [] ∧
      (∀ outer v, TransitiveMembers final.headers outer v ↔ NaturalMembers current outer v) ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers := by
  dsimp only
  let current := withBackEdge I source target false
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  have proper := (collapse_stage_invariant I registered unique success).links
  have guarded : ∀ key, key ∈ [query source] → state.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact nearestCommonHeader_guard_of_outside I.jungle state.headers strict
      (fun v p link => (proper v p link).1) source target head outside found
  have shape := initializeDeletionAscent_shape current query head state.headers [query source] proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, uniqueTrace, frozen⟩ :=
    executeSourceDeletionNormal_runs current registered head state.headers [query source] proper guarded notStop
  obtain ⟨swept, n, sweep, sweepEmpty, result⟩ := deletionAscentRun_root_not_shortcut shape root notStop run
  rw [result] at release
  refine ⟨empty, ?_, ?_⟩
  · intro outer v
    exact common_header_root_none_release_members_exact I valid registered unique success strict source target head found root outside notTree
      sweep sweepEmpty release empty outer v
  · exact common_header_root_none_release_headers_oracle I valid registered unique success strict source target head found root outside notTree
      sweep sweepEmpty release empty

/-- The ACTUAL accepted-edge selector supplies the computed root and its
entire pending guard/list. The executable result therefore matches every
current family and every immediate header without a supplied current oracle. -/
theorem executeSourceDeletionNormal_selected_root_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (root : state.headers head = none)
    (notStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let guarded := chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    final.queue = [] ∧
      (∀ outer v, TransitiveMembers final.headers outer v ↔ NaturalMembers current outer v) ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers := by
  have heads := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := by
    rw [selected] at heads
    exact heads.symm
  have proper := (collapse_stage_invariant I registered unique success).links
  have pending := chooseDeletionHeader_pending_eq_source_rep I.jungle state.headers strict
    (fun v p link => (proper v p link).1) source target backCross outside head remaining selected
  subst remaining
  exact executeSourceDeletionNormal_common_root_correct I valid registered unique success strict source target head found root outside notTree notStop

end LNF.Reducible
