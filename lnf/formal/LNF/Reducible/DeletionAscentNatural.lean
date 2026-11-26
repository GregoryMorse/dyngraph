module

public import LNF.Reducible.DeletionAscent

public section

/-! Real current-return witnesses through literal outer ascent and reseeding.
No correct current contracted group, HU verdict, or desired new forest is
an input. Complete inherited-group and all-and-only leaver semantics remain
separate from these representative-return and actual parent-link results. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionAscentRun_query_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (result : DeletionAscentResult V) (iterations pops : Nat)
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) (source : V) :
    findLoopHead I.jungle result.state.headers
      (deletionReleaseShape_strict (deletionAscentRun_residual shape run).1) source head =
      findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape.sweep) source head :=
  findLoopHead_frozen_query_update I.jungle initial.headers result.state.headers _ _ head
    (deletionAscentRun_frozen shape run) source

theorem deletionAscentRun_cache_frame (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (result : DeletionAscentResult V) (iterations pops : Nat)
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (cache : V → Option V)
    (valid : QueryCacheValid I.jungle initial.headers (deletionSweepShape_strict shape.sweep) head cache) :
    QueryCacheValid I.jungle result.state.headers
      (deletionReleaseShape_strict (deletionAscentRun_residual shape run).1) head cache :=
  queryCache_frozen_update I.jungle initial.headers result.state.headers _ _ head cache valid
    (deletionAscentRun_frozen shape run)

/-- Every later actual surviving-back seed has a real current return at
its new level. The query remains the frozen original-h helper. -/
theorem deletionAscentShape_reseed_natural (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level parent : V) (state : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head level state) (link : state.headers level = some parent)
    (queries : ∀ source, query source = findLoopHead I.jungle state.headers (deletionSweepShape_strict shape.sweep) source head) :
    ∀ key, key ∈ (deletionAscentReseed I query head parent state).queue → NaturalMembers I parent key := by
  intro key seeded
  have parentShape := deletionAscentShape_parent (query := query) shape link
  exact deletionSweepSeeds_natural I valid state.headers (deletionSweepShape_strict shape.sweep) shape.sweep.proper
    query head parent state.body (deletionAscentShape_enclosing parentShape) queries key seeded

/-- Every visited parent assignment made by the whole actual outer driver
has a real current natural return at its assigned parent. -/
theorem deletionAscentRun_returned (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (result : DeletionAscentResult V) (iterations pops : Nat)
    (shape : DeletionAscentShape I.jungle head level initial)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape.sweep) source head)
    (natural : ∀ key, key ∈ initial.queue → NaturalMembers I level key)
    (returned : DeletionSweepReturned I initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) : DeletionSweepReturned I result.state := by
  revert returned natural queries shape
  induction run with
  | shortcut level state stop => intro shape queries natural returned; exact returned
  | finish_none notStop sweep empty next =>
      intro shape queries natural returned
      exact deletionSweepRun_returned I valid query head _ _ _ _ shape.sweep (deletionAscentShape_enclosing shape) queries natural returned sweep
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape queries natural returned
      exact deletionSweepRun_returned I valid query head _ _ _ _ shape.sweep (deletionAscentShape_enclosing shape) queries natural returned sweep
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape queries natural returned
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have currentQueries : ∀ source, query source = findLoopHead I.jungle swept.headers (deletionSweepShape_strict sweptShape.sweep) source head := by
        intro source
        exact (queries source).trans
          (deletionSweepRun_query_frame I query head level initial swept n (deletionAscentShape_enclosing shape) shape.sweep sweep source).symm
      exact ih (deletionAscentShape_parent sweptShape next) currentQueries
        (deletionAscentShape_reseed_natural I valid query head level parent swept sweptShape next currentQueries)
        (deletionSweepRun_returned I valid query head level initial swept n shape.sweep (deletionAscentShape_enclosing shape) queries natural returned sweep)

/-- If the computed destination is nonempty, every residual pending
representative has a surviving current return there. The actual shortcut
and real reseed witnesses derive this fact; a correct destination is not
assumed. This does not yet identify every inherited group's membership. -/
theorem deletionAscentRun_pending_destination_natural (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (result : DeletionAscentResult V) (iterations pops : Nat)
    (shape : DeletionAscentShape I.jungle head level initial)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape.sweep) source head)
    (natural : ∀ key, key ∈ initial.queue → NaturalMembers I level key)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∀ parent, result.destination = some parent → ∀ key, key ∈ result.state.remaining → NaturalMembers I parent key := by
  revert natural queries shape
  induction run with
  | shortcut level state stop =>
      intro shape queries natural parent destination key pending
      have same : level = parent := Option.some.inj destination
      subst parent
      exact deletionSweepShortcut_natural I valid head level state shape.sweep (deletionAscentShape_enclosing shape)
        (fun key pending => Or.inl (shape.pendingGuarded key pending)) natural stop key pending
  | finish_none notStop sweep empty next =>
      intro shape queries natural parent destination
      contradiction
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape queries natural parent destination key pending
      exact False.elim (List.not_mem_nil (pendingEmpty ▸ pending))
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape queries natural
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have currentQueries : ∀ source, query source = findLoopHead I.jungle swept.headers (deletionSweepShape_strict sweptShape.sweep) source head := by
        intro source
        exact (queries source).trans
          (deletionSweepRun_query_frame I query head level initial swept n (deletionAscentShape_enclosing shape) shape.sweep sweep source).symm
      exact ih (deletionAscentShape_parent sweptShape next) currentQueries
        (deletionAscentShape_reseed_natural I valid query head level parent swept sweptShape next currentQueries)

omit [DecidableEq V] in
theorem deletionAscent_initial_strict (J : Jungle V) (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → J.Anc parent key ∧ parent ≠ key) : StrictHeaders J headers :=
  fun key parent link => proper_ancestor_pre_lt (proper key parent link).1 (proper key parent link).2

/-- The source starts with a real back-source scan at h and an empty body;
its actual selected pending guard is the remaining dispatcher obligation. -/
theorem initializeDeletionAscent_shape (I : CollapseInputs V) (query : V → V) (head : V)
    (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head) :
    DeletionAscentShape I.jungle head head (initializeDeletionSweep I query head head headers [] remaining) :=
  ⟨initializeDeletionSweep_shape I query head head headers [] remaining proper (by simp),
    by simp [initializeDeletionSweep], guarded, Or.inl rfl⟩

/-- Bind the complete outer loop to the literal initial surviving-back
scan, empty body and ACTUAL frozen findLoopHead helper. -/
@[expose] def executeSourceDeletionAscent (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head) : DeletionAscentResult V :=
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  let initial := initializeDeletionSweep I query head head headers [] remaining
  executeDeletionAscent I registered query head head initial (initializeDeletionAscent_shape I query head headers remaining proper guarded)

/-- The literal source outer execution terminates, counts every level and
inner pop, preserves caches/proper residual guards, and derives real returns
at the computed destination without assuming an accepted current oracle. -/
theorem executeSourceDeletionAscent_spec (I : CollapseInputs V) (valid : ValidInput I) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let initial := initializeDeletionSweep I query head head headers [] remaining
    let final := executeSourceDeletionAscent I registered head headers remaining proper guarded
    ∃ iterations pops, DeletionAscentRun I query head head initial final iterations pops ∧
      iterations ≤ I.jungle.pre (some head) + 1 ∧ pops ≤ I.vertices.length ∧
      DeletionReleaseShape I.jungle head final.state.body (deletionReleaseStateOfSweep final.state) ∧ final.state.body.Nodup ∧
      DeletionReleaseHeaderChain final.state.headers head final.destination ∧
      FrozenQueryUpdate I.jungle headers final.state.headers head ∧ DeletionSweepReturned I final.state ∧
      (∀ parent, final.destination = some parent → ∀ key, key ∈ final.state.remaining → NaturalMembers I parent key) ∧
      (final.destination = some head ↔ DeletionSweepShortcut I.jungle initial) := by
  dsimp only
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  let initial := initializeDeletionSweep I query head head headers [] remaining
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  have queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape.sweep) source head := fun _ => rfl
  have natural : ∀ key, key ∈ initial.queue → NaturalMembers I head key :=
    deletionSweepSeeds_natural I valid headers (deletionSweepShape_strict shape.sweep) proper query head head []
      (ancestor_refl I.jungle head) queries
  have returned : DeletionSweepReturned I initial := by
    intro key parent impossible
    exact False.elim (List.not_mem_nil impossible)
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  have residual := deletionAscentRun_residual shape run
  have bound := deletionAscentRun_pops_bound I registered shape run
  exact ⟨iterations, pops, run, deletionAscentRun_iterations_bound shape run, by simpa [initial, initializeDeletionSweep] using bound,
    residual.1, residual.2, deletionAscentRun_release_chain shape run, deletionAscentRun_frozen shape run,
    deletionAscentRun_returned I valid query head head initial _ iterations pops shape queries natural returned run,
    deletionAscentRun_pending_destination_natural I valid query head head initial _ iterations pops shape queries natural run,
    deletionAscentRun_same_head_iff shape run⟩

end LNF.Reducible
