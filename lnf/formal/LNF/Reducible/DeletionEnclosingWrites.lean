module

public import LNF.Reducible.DeletionEnclosingFamilies

public section

/-! Whole original-group return semantics at actual non-root parent writes.
The literal total source loops compute their destination and execute every
write. Proper old inner families derive from computed NCA; representative
soundness therefore certifies ALL inherited members of each changed group.
Full shared-body completeness and nearest surviving parents remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every actual visited/released original-h child with a nonempty final
parent carries ALL its inherited old members' current natural returns there.
The actual frozen scan, loops, completed release and pop bound are derived;
no current group, correct destination or completed execution is supplied. -/
theorem executeSourceDeletionNormal_original_groups_return (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (notTree : ¬ I.jungle.realTreeEdge source target) (remaining : List V)
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let query := fun v => findLoopHead I.jungle state.headers strict v head
    let initial := initializeDeletionSweep current query head head state.headers [] remaining
    let ascent := executeSourceDeletionAscent current registered head state.headers remaining proper guarded
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ I.vertices.length ∧
      (∀ key, key ∈ ascent.state.body ++ trace → state.headers key = some head →
        ∀ parent, final.headers key = some parent →
        ∀ vertex, vertex = key ∨ TransitiveMembers state.headers key vertex → NaturalMembers current parent vertex) := by
  dsimp only
  let current := withBackEdge I source target false
  have proper := (collapse_stage_invariant I registered unique success).links
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  obtain ⟨iterations, pops, trace, run, release, empty, bound, returned⟩ :=
    executeSourceDeletionNormal_returns current currentValid registered head state.headers remaining proper guarded notStop
  refine ⟨iterations, pops, trace, run, release, empty, bound, ?_⟩
  intro key captured headed parent link vertex inherited
  exact common_header_original_group_at_parent I valid registered unique success strict source target head found headed
    (returned key captured parent link) inherited

/-- Bind whole changed-group returns to the ACTUAL accepted-edge selector,
including a non-root enclosing destination. Every selected pending guard
and computed common header follows from old execution and primitive geometry. -/
theorem executeSelectedDeletionNormal_original_groups_return (I : CollapseInputs V) (valid : ValidInput I)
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
    let query := fun v => findLoopHead I.jungle state.headers strict v head
    let initial := initializeDeletionSweep current query head head state.headers [] remaining
    let ascent := executeSourceDeletionAscent current registered head state.headers remaining proper guarded
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∃ iterations pops trace, DeletionAscentRun current query head head initial ascent iterations pops ∧
      DeletionReleaseRun current query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ I.vertices.length ∧
      (∀ key, key ∈ ascent.state.body ++ trace → state.headers key = some head →
        ∀ parent, final.headers key = some parent →
        ∀ vertex, vertex = key ∨ TransitiveMembers state.headers key vertex → NaturalMembers current parent vertex) := by
  have heads := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := by
    rw [selected] at heads
    exact heads.symm
  exact executeSourceDeletionNormal_original_groups_return I valid registered unique success strict source target head found notTree remaining
    (chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
      edge crossGeometry outside head remaining selected) notStop

end LNF.Reducible
