module

public import LNF.Reducible.DeletionPairWork
import LNF.Reducible.DeletionAscentRelease

public section

/-! Pair counts attached to the complete existing source continuation
callers, including their actual final release. Initial seed queues,
queries and level shapes are derived from literal source construction;
no correct current family, accepted result or pair-cost certificate is
assumed. Physical Python/container trace binding remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

/-- The direct-headed source continuation produces an exact pair trace
for its actual ascent and the actual release returned by the whole call. -/
theorem executeSourceDeletionNormal_pairs_le_square_depth (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (head : V) (headers : V → Option V)
    (remaining : List V) (unique : remaining.Nodup)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let initial := initializeDeletionSweep I query head head headers [] remaining
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∃ iterations pops releaseTrace visits tests,
      DeletionAscentPairRun I query head head initial ascent iterations pops visits tests ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body
        (deletionReleaseStateOfSweep ascent.state) final releaseTrace ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length ≤ I.vertices.length * I.vertices.length * jungleDepth I.jungle I.vertices := by
  dsimp only
  let query : V → V := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
  obtain ⟨iterations, pops, releaseTrace, run, release, _, _, _, _, _⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  obtain ⟨visits, tests, traced⟩ := deletionAscentRun_has_pair_trace run
  have shape := initializeDeletionSweep_shape I query head head headers [] remaining proper (by simp)
  have pending := List.Nodup.length_le_of_subset unique (fun node _ => registered node)
  have queue := initializeDeletionSweep_queue_le_vertices I query head head headers [] remaining
  have maximum := parentDepth_le_jungleDepth I.jungle I.vertices (registered head)
  have pairBound := deletionAscentPairRun_pair_count_le_depth shape (ancestor_refl I.jungle head) pending queue traced
  exact ⟨iterations, pops, releaseTrace, visits, tests, traced, release,
    Nat.le_trans (deletionAscentRun_parentDepth_bound shape (ancestor_refl I.jungle head) run) maximum,
    Nat.le_trans pairBound (Nat.mul_le_mul_left _ maximum)⟩

/-- Actual firstAncestorHeader back-cross selection and its physical
singleton pending caller derive n*d, and hence the manuscript n^2*d.
The singleton and proper initial shape are source conclusions. -/
theorem executeSourceDeletionBackCrossNormal_pair_bounds (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head)
    (notStop : let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] [query source])) :
    let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
    let initial := initializeDeletionSweep I query head head headers [] [query source]
    let ascent := executeSourceDeletionBackCrossAscent I registered headers proper source target head backCross found
    let final := executeSourceDeletionBackCrossNormal I registered headers proper source target head backCross found notStop
    ∃ iterations pops releaseTrace visits tests,
      DeletionAscentPairRun I query head head initial ascent iterations pops visits tests ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body
        (deletionReleaseStateOfSweep ascent.state) final releaseTrace ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length ≤ I.vertices.length * jungleDepth I.jungle I.vertices ∧
      tests.length ≤ I.vertices.length * I.vertices.length * jungleDepth I.jungle I.vertices := by
  dsimp only
  let query : V → V := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
  obtain ⟨iterations, pops, releaseTrace, run, release, _, _, _, _, _⟩ :=
    executeSourceDeletionBackCrossNormal_spec I registered headers proper source target head backCross found notStop
  obtain ⟨visits, tests, traced⟩ := deletionAscentRun_has_pair_trace run
  have shape := initializeDeletionAscent_backcross_shape I headers proper source target head backCross found
  have maximum := parentDepth_le_jungleDepth I.jungle I.vertices (registered head)
  have pairBound := deletionAscentPairRun_pair_count_le_depth shape.sweep (ancestor_refl I.jungle head)
    (pendingSize := 1) (by simp [initializeDeletionSweep])
    (initializeDeletionSweep_queue_le_vertices I query head head headers [] [_]) traced
  have small : tests.length ≤ I.vertices.length * jungleDepth I.jungle I.vertices := by
    apply Nat.le_trans ?_ (Nat.mul_le_mul_left _ maximum)
    simpa only [Nat.one_mul] using pairBound
  have positive := List.length_pos_of_mem (registered head)
  have square : I.vertices.length ≤ I.vertices.length * I.vertices.length := by
    have bound := Nat.mul_le_mul_left I.vertices.length positive
    simpa only [Nat.mul_one] using bound
  exact ⟨iterations, pops, releaseTrace, visits, tests, traced, release,
    Nat.le_trans (deletionAscentRun_parentDepth_bound shape.sweep (ancestor_refl I.jungle head) run) maximum,
    small, Nat.le_trans small (Nat.mul_le_mul_right _ square)⟩

/-- The algebraic linear-depth charge used by the paper's O(d)-per-test
account. This does not assert a complete physical Python runtime. -/
theorem deletionAscentPairRun_linear_depth_charge_le {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)}
    (registered : ∀ node, node ∈ I.vertices)
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (pending : initial.remaining.length ≤ I.vertices.length) (queue : initial.queue.length ≤ I.vertices.length)
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    tests.length * jungleDepth I.jungle I.vertices ≤
      I.vertices.length * I.vertices.length * jungleDepth I.jungle I.vertices * jungleDepth I.jungle I.vertices := by
  have bound := deletionAscentPairRun_pair_count_le_depth shape enclosing pending queue run
  have maximum := parentDepth_le_jungleDepth I.jungle I.vertices (registered level)
  have testsBound := Nat.le_trans bound (Nat.mul_le_mul_left _ maximum)
  exact Nat.mul_le_mul_right _ testsBound

end LNF.Reducible
