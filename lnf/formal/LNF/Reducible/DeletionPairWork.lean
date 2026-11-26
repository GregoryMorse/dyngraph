module

public import LNF.Reducible.DeletionPairTrace
public import LNF.ParentDepth

public section

/-! Actual deletion pair counts from source-produced seed queues and
strict parent depth. No timestamp gap, successful desired forest, current
HU or wished pair bound is assumed. Pending lists may repeat; a true
source singleton or Nodup pending set supplies its own cardinality. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

/-- Even the raw mapped seed enumeration, before any physical set
coalescing, has at most one entry per registered source. -/
theorem deletionSweepSeeds_length_le_vertices (I : CollapseInputs V) (query : V → V)
    (head level : V) (headers : V → Option V) (body : List V) :
    (deletionSweepSeeds I query head level headers body).length ≤ I.vertices.length := by
  unfold deletionSweepSeeds
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem initializeDeletionSweep_queue_le_vertices (I : CollapseInputs V) (query : V → V)
    (head level : V) (headers : V → Option V) (body remaining : List V) :
    (initializeDeletionSweep I query head level headers body remaining).queue.length ≤ I.vertices.length :=
  deletionSweepSeeds_length_le_vertices I query head level headers body

/-- Every actual legal pop order ascends at most the STRUCTURAL depth.
Only sweep properness and the current level's enclosing ancestry are used. -/
theorem deletionAscentRun_parentDepth_bound {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    iterations ≤ parentDepth I.jungle (some level) := by
  revert shape enclosing
  induction run with
  | shortcut level state stop =>
      intro shape enclosing
      exact parentDepth_positive I.jungle level
  | @finish_none level initial swept n notStop sweep empty next =>
      intro shape enclosing
      exact parentDepth_positive I.jungle level
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      intro shape enclosing
      exact parentDepth_positive I.jungle level
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape enclosing
      have sweptShape := deletionSweepRun_shape enclosing shape sweep
      have link := sweptShape.proper level parent next
      have lower := proper_ancestor_depth_lt I.jungle link.1 link.2
      have parentShape : DeletionSweepShape I.jungle head parent (deletionAscentReseed I query head parent swept) :=
        initializeDeletionSweep_shape I query head parent swept.headers swept.body swept.remaining
          sweptShape.proper sweptShape.bodyNodup
      have bound := ih parentShape (ancestor_trans link.1 enclosing)
      omega

/-- Initial pending size cannot grow, and EVERY later queue is actually
reseeded from the source's filtered/mapped registry. -/
theorem deletionAscentPairRun_visit_sizes {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)} {pendingSize : Nat}
    (pendingBound : initial.remaining.length ≤ pendingSize) (queueBound : initial.queue.length ≤ I.vertices.length)
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    ∀ state, state ∈ visits → state.remaining.length ≤ pendingSize ∧ state.queue.length ≤ I.vertices.length := by
  revert pendingBound queueBound
  induction run with
  | shortcut level state stop =>
      intro pendingBound queueBound current included
      have same := List.mem_singleton.mp included
      subst current
      exact ⟨pendingBound, queueBound⟩
  | @finish_none level initial swept n notStop sweep empty next =>
      intro pendingBound queueBound current included
      have same := List.mem_singleton.mp included
      subst current
      exact ⟨pendingBound, queueBound⟩
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      intro pendingBound queueBound current included
      have same := List.mem_singleton.mp included
      subst current
      exact ⟨pendingBound, queueBound⟩
  | @ascend level parent initial swept n iterations pops result visits tests notStop sweep empty next pendingNonempty tail ih =>
      intro pendingBound queueBound current included
      rcases List.mem_cons.mp included with same | later
      · subst current
        exact ⟨pendingBound, queueBound⟩
      · have remaining : (deletionAscentReseed I query head parent swept).remaining.length ≤ pendingSize := by
          change swept.remaining.length ≤ pendingSize
          exact Nat.le_trans (deletionSweepRun_remaining_length_le sweep) pendingBound
        have queue : (deletionAscentReseed I query head parent swept).queue.length ≤ I.vertices.length :=
          initializeDeletionSweep_queue_le_vertices I query head parent swept.headers swept.body swept.remaining
        exact ih remaining queue current later

theorem deletionAscentPairRun_pair_count_le_iterations {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)} {pendingSize : Nat}
    (pendingBound : initial.remaining.length ≤ pendingSize) (queueBound : initial.queue.length ≤ I.vertices.length)
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    tests.length ≤ pendingSize * I.vertices.length * iterations := by
  have sizes := deletionAscentPairRun_visit_sizes pendingBound queueBound run
  calc
    tests.length ≤ vertexWeightSum (fun state => state.remaining.length * state.queue.length) visits :=
      deletionAscentPairRun_tests_le_itemized run
    _ ≤ vertexWeightSum (fun _ => pendingSize * I.vertices.length) visits := by
      apply vertexWeightSum_mono
      intro state included
      have size := sizes state included
      exact Nat.mul_le_mul size.1 size.2
    _ = visits.length * (pendingSize * I.vertices.length) := by
      simpa only [Nat.one_mul, vertexWeightSum_one] using
        vertexWeightSum_mul_right (fun _ : DeletionSweepState V => 1) (pendingSize * I.vertices.length) visits
    _ = pendingSize * I.vertices.length * iterations := by
      rw [deletionAscentPairRun_visit_count run, Nat.mul_comm]

theorem deletionAscentPairRun_pair_count_le_depth {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    {visits : List (DeletionSweepState V)} {tests : List (V × V)} {pendingSize : Nat}
    (shape : DeletionSweepShape I.jungle head level initial) (enclosing : I.jungle.Anc level head)
    (pendingBound : initial.remaining.length ≤ pendingSize) (queueBound : initial.queue.length ≤ I.vertices.length)
    (run : DeletionAscentPairRun I query head level initial result iterations pops visits tests) :
    tests.length ≤ pendingSize * I.vertices.length * parentDepth I.jungle (some level) :=
  Nat.le_trans (deletionAscentPairRun_pair_count_le_iterations pendingBound queueBound run)
    (Nat.mul_le_mul_left _ (deletionAscentRun_parentDepth_bound shape enclosing (deletionAscentPairRun_forget run)))

/-- The actual total physical-pending source executor, initialized by the
actual seed producer. Its trace and costs are OUTPUT conclusions. -/
theorem executeInitializedDeletionAscentPhysical_pair_bound (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (query : V → V) (head level : V)
    (headers : V → Option V) (body remaining : List V)
    (shape : DeletionAscentPhysicalShape I.jungle head level
      (initializeDeletionSweep I query head level headers body remaining)) :
    ∃ iterations pops visits tests,
      DeletionAscentPairRun I query head level (initializeDeletionSweep I query head level headers body remaining)
        (executeDeletionAscentPhysical I registered query head level
          (initializeDeletionSweep I query head level headers body remaining) shape) iterations pops visits tests ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length ≤ remaining.length * I.vertices.length * jungleDepth I.jungle I.vertices := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head level _ shape
  obtain ⟨visits, tests, traced⟩ := deletionAscentRun_has_pair_trace run
  have enclosing := deletionAscentPhysicalShape_enclosing shape
  have maximum := parentDepth_le_jungleDepth I.jungle I.vertices (registered level)
  refine ⟨iterations, pops, visits, tests, traced,
    Nat.le_trans (deletionAscentRun_parentDepth_bound shape.sweep enclosing run) maximum, ?_⟩
  have bound := deletionAscentPairRun_pair_count_le_depth shape.sweep enclosing (Nat.le_refl remaining.length)
    (initializeDeletionSweep_queue_le_vertices I query head level headers body remaining) traced
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ maximum)

/-- The EXACT manuscript n^2*d numerical clause for any actual pending set;
its Nodup cardinality is structural, not an assumed pair-test cost bound. -/
theorem executeInitializedDeletionAscentPhysical_pairs_le_square_depth (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (query : V → V) (head level : V)
    (headers : V → Option V) (body remaining : List V) (unique : remaining.Nodup)
    (shape : DeletionAscentPhysicalShape I.jungle head level
      (initializeDeletionSweep I query head level headers body remaining)) :
    ∃ iterations pops visits tests,
      DeletionAscentPairRun I query head level (initializeDeletionSweep I query head level headers body remaining)
        (executeDeletionAscentPhysical I registered query head level
          (initializeDeletionSweep I query head level headers body remaining) shape) iterations pops visits tests ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length ≤ I.vertices.length * I.vertices.length * jungleDepth I.jungle I.vertices := by
  obtain ⟨iterations, pops, visits, tests, traced, levels, pairs⟩ :=
    executeInitializedDeletionAscentPhysical_pair_bound I registered query head level headers body remaining shape
  have pending := List.Nodup.length_le_of_subset unique (fun node _ => registered node)
  exact ⟨iterations, pops, visits, tests, traced, levels,
    Nat.le_trans pairs (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pending))⟩

/-- All source dispatch branches use a singleton pending worklist. The
source-specific stronger n*d count also follows without a size premise. -/
theorem executeInitializedDeletionAscentPhysical_singleton_pairs_le (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (query : V → V) (head level pending : V)
    (headers : V → Option V) (body : List V)
    (shape : DeletionAscentPhysicalShape I.jungle head level
      (initializeDeletionSweep I query head level headers body [pending])) :
    ∃ iterations pops visits tests,
      DeletionAscentPairRun I query head level (initializeDeletionSweep I query head level headers body [pending])
        (executeDeletionAscentPhysical I registered query head level
          (initializeDeletionSweep I query head level headers body [pending]) shape) iterations pops visits tests ∧
      iterations ≤ jungleDepth I.jungle I.vertices ∧
      tests.length ≤ I.vertices.length * jungleDepth I.jungle I.vertices := by
  obtain ⟨iterations, pops, visits, tests, traced, levels, pairs⟩ :=
    executeInitializedDeletionAscentPhysical_pair_bound I registered query head level headers body [pending] shape
  exact ⟨iterations, pops, visits, tests, traced, levels,
    by simpa only [List.length_singleton, Nat.one_mul] using pairs⟩

end LNF.Reducible
