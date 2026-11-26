module

public import LNF.Reducible.DeletionNormalDriver

public section

/-! Complete maintained arrays, shared-scan dissolution and counters for
normal non-tree deletion after a failed first shortcut. Primitive accepted
edge geometry and the literal selector derive all guards and current
acceptance; no root or correct current oracle/family is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem executeSourceDeletionMaintainedNormal_selected_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (notStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := maintainedDeletion_proper I registered unique state invariant.1
    let guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionMaintainedNormal current registered head state remaining proper guarded notStop
    MaintainedInvariant current final := by
  dsimp only
  let current := withBackEdge I source target false
  have proper := maintainedDeletion_proper I registered unique state invariant.1
  have guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
    edge crossGeometry outside head remaining selected
  let final := executeSourceDeletionMaintainedNormal current registered head state remaining proper guarded notStop
  obtain ⟨old, oldRun, headers, types⟩ := invariant.1
  have oldStrict : StrictHeaders I.jungle old.headers := by rw [← headers]; exact strict
  have oldSelected : chooseDeletionHeader I.jungle old.headers oldStrict source target backCross = some (head, remaining) := by
    simpa only [headers] using selected
  have oldNotStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep current (fun v => findLoopHead I.jungle old.headers oldStrict v head) head head old.headers [] remaining) := by
    simpa only [headers] using notStop
  have correct := executeSourceDeletionNormal_selected_correct I valid registered unique oldRun oldStrict source target backCross
    edge crossGeometry outside notTree head remaining oldSelected oldNotStop
  obtain ⟨oracle, oracleRun, oracleHeaders⟩ := correct.2.2
  have finalHeaders : final.headers = oracle.headers := by
    apply (executeSourceDeletionMaintainedNormal_headers current registered head state remaining proper guarded notStop).trans
    simpa only [headers, current, withBackEdge] using oracleHeaders
  have heads := chooseDeletionHeader_head_common I valid registered unique oldRun oldStrict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle old.headers oldStrict source target = some head := by
    rw [oldSelected] at heads
    exact heads.symm
  have different : source ≠ target := by
    intro same
    subst target
    exact outside (ancestor_refl I.jungle source)
  have finalTypes : final.types = oracle.types := by
    apply (executeSourceDeletionMaintainedNormal_types current registered head state remaining proper guarded notStop).trans
    simpa only [headers, current, withBackEdge] using applyDeletionDissolution_fixed_oracle_types I valid registered unique oldRun oldStrict source target head found different notTree
      oracleRun state headers types
  exact ⟨⟨oracle, oracleRun, finalHeaders, finalTypes⟩,
    executeSourceDeletionMaintainedNormal_counts_exact current registered unique head state remaining proper guarded notStop invariant.2⟩

/-- Explicit paper R1, R2 and semantic R3 for the same complete maintained
normal continuation at every common head, derived from its proved arrays and literal counts. -/
theorem executeSourceDeletionMaintainedNormal_selected_r1_r2_r3 (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (notStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := maintainedDeletion_proper I registered unique state invariant.1
    let guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionMaintainedNormal current registered head state remaining proper guarded notStop
    ForestExact current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  have correct := executeSourceDeletionMaintainedNormal_selected_invariant I valid registered unique state invariant strict source target backCross
    edge crossGeometry outside notTree head remaining selected notStop
  exact ⟨correct.1, forest_exact_dominance_nested (withBackEdge I source target false) registered unique _ correct.1,
    maintained_types_counts_exact (withBackEdge I source target false) registered unique _ correct⟩

end LNF.Reducible
