module

public import LNF.Reducible.DeletionGlobalEntries
import LNF.Reducible.Deletion

public section

/-! Complete normal fixed-jungle non-tree source driver, at any computed
common header. All families, immediate parents and current collapse
acceptance are derived from old validity/HU and the actual selector.
Successful first shortcuts and repaired tree paths remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem executeSourceDeletionNormal_common_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target)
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
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨state, success⟩
  have currentHU := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr currentHU
  refine ⟨empty, ?_, oracle, oracleRun, ?_⟩
  · exact executeSourceDeletionNormal_common_all_families_exact I valid registered unique success strict source target head found outside notTree
      [query source] rfl guarded notStop
  · exact executeSourceDeletionNormal_common_headers_eq I valid registered unique success strict source target head found outside notTree
      [query source] rfl guarded notStop oracleRun

theorem executeSourceDeletionNormal_selected_correct (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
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
  exact executeSourceDeletionNormal_common_correct I valid registered unique success strict source target head found outside notTree notStop

end LNF.Reducible
