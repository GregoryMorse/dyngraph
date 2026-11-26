module

public import LNF.Reducible.DeletionDissolution

public section

/-! Full maintained-state normal root continuation: one real frozen initial
scan is shared by literal dissolution and both source loops. The complete
R1--R3 result uses actual selected-root geometry and old state invariants.
No current oracle, current-family promise or completed run is supplied. Full
repair/early-return/rollback and concrete backend/cost refinement are separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Old R1 supplies actual proper links needed by the executable; this
proof-only extraction does not run an oracle to compute updated state. -/
theorem maintainedDeletion_proper (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) :
    ∀ key parent, state.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key := by
  obtain ⟨old, oldRun, headers, types⟩ := forest
  intro key parent link
  rw [headers] at link
  exact (collapse_stage_invariant I registered unique oldRun).links key parent link

/-- The actual fixed-jungle selected list is guarded using old R1 and
primitive accepted-edge/non-forward geometry, not a correct pending promise. -/
theorem maintainedDeletion_selected_guard (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining)) :
    ∀ key, key ∈ remaining → state.headers key = some head := by
  obtain ⟨old, oldRun, headers, types⟩ := forest
  have oldStrict : StrictHeaders I.jungle old.headers := by rw [← headers]; exact strict
  have oldSelected : chooseDeletionHeader I.jungle old.headers oldStrict source target backCross = some (head, remaining) := by
    simpa only [headers] using selected
  intro key present
  rw [headers]
  exact chooseDeletionHeader_pending_guard_of_outside I valid registered unique oldRun oldStrict source target backCross
    edge crossGeometry outside head remaining oldSelected key present

/-- Literal normal continuation on maintained arrays and cached counters.
ONE frozen real initial scan feeds dissolution and the actual outer/release
loops; only headers are written by the loops. The first shortcut failure is
the source branch condition, not an output correctness assumption. -/
@[expose] def executeSourceDeletionMaintainedNormal (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ key parent, state.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head state.headers [] remaining)) : MaintainedState V :=
  let query := fun source => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) source head
  let initial := initializeDeletionSweep I query head head state.headers [] remaining
  let demoted := applyDeletionDissolutionFromScan I head state initial.queue
  let final := executeDeletionAscentRelease I registered query head initial
    (initializeDeletionAscent_shape I query head state.headers remaining proper guarded) notStop
  { demoted with headers := final.headers }

theorem executeSourceDeletionMaintainedNormal_headers (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ key parent, state.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head state.headers [] remaining)) :
    (executeSourceDeletionMaintainedNormal I registered head state remaining proper guarded notStop).headers =
      (executeSourceDeletionNormal I registered head state.headers remaining proper guarded notStop).headers := rfl

theorem executeSourceDeletionMaintainedNormal_types (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ key parent, state.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head state.headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) source head
    (executeSourceDeletionMaintainedNormal I registered head state remaining proper guarded notStop).types =
      (applyDeletionDissolution I query head state).types := rfl

theorem executeSourceDeletionMaintainedNormal_counts_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (head : V) (state : MaintainedState V) (remaining : List V)
    (proper : ∀ key parent, state.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle state.headers (deletionAscent_initial_strict I.jungle state.headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head state.headers [] remaining))
    (counts : CountsExact I.vertices state) :
    CountsExact I.vertices (executeSourceDeletionMaintainedNormal I registered head state remaining proper guarded notStop) := by
  exact applyDeletionDissolution_counts_exact I unique _ head state counts (registered head)

/-- ALL R1 arrays and exact counters agree with fresh collapse for the
actual selected root NORMAL continuation, including literal initial
SELF/NONHEADER fallback. All accepted source loops terminate internally. -/
theorem executeSourceDeletionMaintainedNormal_selected_root_invariant (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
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
  have oldRoot : old.headers head = none := by rw [← headers]; exact root
  have oldNotStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep current (fun v => findLoopHead I.jungle old.headers oldStrict v head) head head old.headers [] remaining) := by
    simpa only [headers] using notStop
  have correct := executeSourceDeletionNormal_selected_root_correct I valid registered unique oldRun oldStrict source target backCross
    edge crossGeometry outside notTree head remaining oldSelected oldRoot oldNotStop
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
root normal continuation, derived from its proved arrays and literal counts. -/
theorem executeSourceDeletionMaintainedNormal_selected_root_r1_r2_r3 (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (invariant : MaintainedInvariant I state)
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
    let proper := maintainedDeletion_proper I registered unique state invariant.1
    let guarded := maintainedDeletion_selected_guard I valid registered unique state invariant.1 strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionMaintainedNormal current registered head state remaining proper guarded notStop
    ForestExact current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  have correct := executeSourceDeletionMaintainedNormal_selected_root_invariant I valid registered unique state invariant strict source target backCross
    edge crossGeometry outside notTree head remaining selected root notStop
  exact ⟨correct.1, forest_exact_dominance_nested (withBackEdge I source target false) registered unique _ correct.1,
    maintained_types_counts_exact (withBackEdge I source target false) registered unique _ correct⟩

end LNF.Reducible
