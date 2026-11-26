module

public import LNF.Reducible.DeletionAscentNatural

public section

/-! Bind actual outer ascent to actual release when the first shortcut
fails. The program derives its destination, shape and changed-head proof.
Ascent's visited body and release's real pop trace are disjoint; together
they support one finite pop bound. Same-head release completion/cost and
full all-and-only surviving forest semantics remain separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem executeDeletionAscent_release_shape (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head level initial) :
    let result := executeDeletionAscent I registered query head level initial shape
    DeletionReleaseShape I.jungle head result.state.body (deletionReleaseStateOfSweep result.state) := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head level initial shape
  exact (deletionAscentRun_residual shape run).1

theorem executeDeletionAscent_release_destination (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head level initial) :
    let result := executeDeletionAscent I registered query head level initial shape
    DeletionReleaseDestination I.jungle head result.destination := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head level initial shape
  exact deletionReleaseHeaderChain_destination I.jungle head _ _ (deletionAscentRun_residual shape run).1 _
    (deletionAscentRun_release_chain shape run)

theorem executeDeletionAscent_release_different (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head head initial) (notStop : ¬ DeletionSweepShortcut I.jungle initial) :
    (executeDeletionAscent I registered query head head initial shape).destination ≠ some head := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  exact fun same => notStop ((deletionAscentRun_same_head_iff shape run).mp same)

/-- Both literal source loops, after a failed first shortcut. No correct
surviving destination or completed release queue is supplied. -/
@[expose] def executeDeletionAscentRelease (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head head initial) (notStop : ¬ DeletionSweepShortcut I.jungle initial) : DeletionReleaseState V :=
  let ascent := executeDeletionAscent I registered query head head initial shape
  executeDeletionRelease I registered query head ascent.destination ascent.state.body
    (executeDeletionAscent_release_destination I registered query head head initial shape)
    (executeDeletionAscent_release_different I registered query head initial shape notStop)
    (deletionReleaseStateOfSweep ascent.state)
    (executeDeletionAscent_release_shape I registered query head head initial shape)

theorem executeDeletionAscentRelease_runs (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head head initial) (notStop : ¬ DeletionSweepShortcut I.jungle initial) :
    let ascent := executeDeletionAscent I registered query head head initial shape
    let final := executeDeletionAscentRelease I registered query head initial shape notStop
    ∃ iterations pops trace, DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧ final.queue = [] := by
  dsimp only
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscent_run I registered query head head initial shape
  obtain ⟨trace, release, empty⟩ := executeDeletionRelease_run I registered query head _ _
    (executeDeletionAscent_release_destination I registered query head head initial shape)
    (executeDeletionAscent_release_different I registered query head initial shape notStop)
    _ (executeDeletionAscent_release_shape I registered query head head initial shape)
  exact ⟨iterations, pops, trace, run, release, empty⟩

/-- The release trace contains no visited key, and neither set has repeats.
This is the source's fixed body exclusion, not a new release visited set. -/
theorem deletionAscentReleaseRun_joint_nodup {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (different : ascent.destination ≠ some head)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace) :
    (ascent.state.body ++ trace).Nodup := by
  have residual := deletionAscentRun_residual shape run
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual.1 _ (deletionAscentRun_release_chain shape run)
  refine List.nodup_append.mpr ⟨residual.2, deletionReleaseRun_trace_nodup residual.1 enclosing different release, ?_⟩
  intro key visited other released same
  subst other
  exact deletionReleaseRun_body_fresh residual.1 enclosing release key released visited

/-- All actual inner-sweep and release pops share one registry bound. -/
theorem deletionAscentReleaseRun_pops_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    {query : V → V} {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (different : ascent.destination ≠ some head)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace) :
    initial.body.length + pops + trace.length ≤ I.vertices.length := by
  have unique := deletionAscentReleaseRun_joint_nodup shape run different release
  have bound : (ascent.state.body ++ trace).length ≤ I.vertices.length :=
    unique.length_le_of_subset (fun key present => registered key)
  have length := deletionAscentRun_body_length run
  simp only [List.length_append] at bound
  omega

theorem deletionAscentReleaseRun_frozen {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace) :
    FrozenQueryUpdate I.jungle initial.headers final.headers head := by
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ (deletionAscentRun_release_chain shape run)
  exact frozenQueryUpdate_trans (deletionAscentRun_frozen shape run) (deletionReleaseRun_frozen residual enclosing release)

/-- Full current R2 survives actual ascent followed by actual release.
Both enclosing-path obligations come from the program run. -/
theorem deletionAscentReleaseRun_dominance_nested (I : CollapseInputs V) (query : V → V) (head : V)
    (initial : DeletionSweepState V) (ascent : DeletionAscentResult V) (iterations pops : Nat)
    (final : DeletionReleaseState V) (trace : List V)
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (maintained : MaintainedState V) (headers : maintained.headers = initial.headers)
    (r2 : DominanceNested I maintained) : DominanceNested I { maintained with headers := final.headers } := by
  have atAscent := deletionAscentRun_dominance_nested I query head head initial ascent iterations pops shape run maintained headers r2
  have residual := (deletionAscentRun_residual shape run).1
  have chain := deletionAscentRun_release_chain shape run
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ chain
  exact deletionReleaseRun_dominance_nested I query head ascent.destination ascent.state.body _ final trace
    residual enclosing release chain { maintained with headers := ascent.state.headers } rfl atAscent

/-- Exact representative release closure and whole-map specification of
both total source loops. Current-family R1 and costs of all scans remain
separate; the bound here counts actual pops and actual outer iterations. -/
theorem executeDeletionAscentRelease_spec (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head head initial) (notStop : ¬ DeletionSweepShortcut I.jungle initial) :
    let ascent := executeDeletionAscent I registered query head head initial shape
    let final := executeDeletionAscentRelease I registered query head initial shape notStop
    ∃ iterations pops trace, DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ iterations ≤ I.vertices.length ∧ initial.body.length + pops + trace.length ≤ I.vertices.length ∧
      (ascent.state.body ++ trace).Nodup ∧ FrozenQueryUpdate I.jungle initial.headers final.headers head ∧
      (∀ key, key ∈ trace ↔ DeletionReleaseClosure I query head ascent.state.body (deletionReleaseStateOfSweep ascent.state) key) ∧
      (∀ key, (DeletionReleaseClosure I query head ascent.state.body (deletionReleaseStateOfSweep ascent.state) key → final.headers key = ascent.destination) ∧
        (¬ DeletionReleaseClosure I query head ascent.state.body (deletionReleaseStateOfSweep ascent.state) key → final.headers key = ascent.state.headers key)) := by
  dsimp only
  obtain ⟨iterations, pops, trace, run, release, empty⟩ := executeDeletionAscentRelease_runs I registered query head initial shape notStop
  have different := executeDeletionAscent_release_different I registered query head initial shape notStop
  exact ⟨iterations, pops, trace, run, release, empty, deletionAscentRun_iterations_registry_bound I registered shape run,
    deletionAscentReleaseRun_pops_bound I registered shape run different release,
    deletionAscentReleaseRun_joint_nodup shape run different release, deletionAscentReleaseRun_frozen shape run release,
    deletionReleaseRun_trace_exact different release empty, deletionReleaseRun_headers_exact different release empty⟩

/-- Concrete initial frozen helper, real surviving-back scan and empty body
for the source branch whose first literal shortcut fails. -/
@[expose] def executeSourceDeletionNormal (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) : DeletionReleaseState V :=
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  let initial := initializeDeletionSweep I query head head headers [] remaining
  executeDeletionAscentRelease I registered query head initial (initializeDeletionAscent_shape I query head headers remaining proper guarded) notStop

theorem executeSourceDeletionNormal_runs (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let initial := initializeDeletionSweep I query head head headers [] remaining
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∃ iterations pops trace, DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ iterations ≤ I.vertices.length ∧ pops + trace.length ≤ I.vertices.length ∧
      (ascent.state.body ++ trace).Nodup ∧ FrozenQueryUpdate I.jungle headers final.headers head := by
  dsimp only
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen, exactClosure, exactHeaders⟩ :=
    executeDeletionAscentRelease_spec I registered _ head _ (initializeDeletionAscent_shape I _ head headers remaining proper guarded) notStop
  exact ⟨iterations, pops, trace, run, release, empty, iterationsBound, by simpa [initializeDeletionSweep] using popsBound, unique, frozen⟩


/-- A real release predecessor has a current return at the computed
nonempty destination whenever the popped representative has one. -/
theorem deletionReleasePop_natural_queue (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head parent : V) (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleaseShape I.jungle head body state) (enclosing : I.jungle.Anc parent head)
    (queued : key ∈ state.queue)
    (queries : ∀ source, query source = findLoopHead I.jungle state.headers (deletionReleaseShape_strict shape) source head)
    (natural : ∀ candidate, candidate ∈ state.queue → NaturalMembers I parent candidate) :
    ∀ candidate, candidate ∈ (deletionReleasePop I query head (some parent) body state key).queue → NaturalMembers I parent candidate := by
  intro candidate included
  rcases (deletionReleasePop_queue I query head (some parent) body state key candidate).mp included with old | added
  · exact natural candidate old.1
  · obtain ⟨_, guard, source, _, edge, _, _, lifted⟩ := (deletionSweepPredKeys_mem I query head head _ body key candidate).mp added
    have guarded : (deletionReleasePop I query head (some parent) body state key).headers candidate = some head := guard.elim id id
    have destination : DeletionReleaseDestination I.jungle head (some parent) := Or.inr ⟨parent, rfl, enclosing⟩
    have nextShape := deletionReleasePop_shape I query head (some parent) body state key shape destination queued
    have querySame := findLoopHead_frozen_query_update I.jungle state.headers
      (deletionReleasePop I query head (some parent) body state key).headers
      (deletionReleaseShape_strict shape) (deletionReleaseShape_strict nextShape) head
      (deletionReleasePop_frozen I query head (some parent) body state key shape destination queued) source
    have actual : findLoopHead I.jungle (deletionReleasePop I query head (some parent) body state key).headers
      (deletionReleaseShape_strict nextShape) source head = candidate := querySame.trans ((queries source).symm.trans lifted)
    have ancestor := deletion_guarded_parent_geometry I.jungle _ head parent candidate nextShape.proper enclosing (Or.inl guarded) |>.1
    obtain ⟨n, run, _⟩ := findLoopHead_run I.jungle (deletionReleasePop I query head (some parent) body state key).headers
      (deletionReleaseShape_strict nextShape) source head
    have sourceBelow := climbRun_subtree (fun v p link => (nextShape.proper v p link).1) run
    rw [actual] at sourceBelow
    have popped := natural key queued
    have returned : Reach (inside (fun a b => I.edge a b = true) (I.jungle.Anc parent)) source parent :=
      reach_trans (Reach.tail Reach.refl ⟨ancestor_trans ancestor sourceBelow, popped.2.1, edge⟩) popped.2.2
    exact deletion_guarded_lift_natural I valid _ (deletionReleaseShape_strict nextShape) nextShape.proper
      head parent source candidate enclosing actual (Or.inl guarded) returned

theorem deletionReleaseRun_natural_queue (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head parent : V) (body : List V) (initial final : DeletionReleaseState V) (trace : List V)
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : I.jungle.Anc parent head)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionReleaseShape_strict shape) source head)
    (natural : ∀ key, key ∈ initial.queue → NaturalMembers I parent key)
    (run : DeletionReleaseRun I query head (some parent) body initial final trace) :
    ∀ key, key ∈ final.queue → NaturalMembers I parent key := by
  have destination : DeletionReleaseDestination I.jungle head (some parent) := Or.inr ⟨parent, rfl, enclosing⟩
  induction run with
  | refl => exact natural
  | pop history key queued ih =>
      have currentShape := deletionReleaseRun_shape shape destination history
      apply deletionReleasePop_natural_queue I valid query head parent body _ key currentShape enclosing queued ?_ ih
      intro source
      exact (queries source).trans
        (deletionReleaseRun_query_frame I query head (some parent) body initial _ _ shape destination history source).symm

/-- Every actually released representative has a current natural return
at its nonempty destination. No correct inherited group is assumed. -/
theorem deletionReleaseRun_released_natural (I : CollapseInputs V) (valid : ValidInput I)
    (query : V → V) (head parent : V) (body : List V) (initial final : DeletionReleaseState V) (trace : List V)
    (shape : DeletionReleaseShape I.jungle head body initial) (enclosing : I.jungle.Anc parent head)
    (queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionReleaseShape_strict shape) source head)
    (natural : ∀ key, key ∈ initial.queue → NaturalMembers I parent key)
    (run : DeletionReleaseRun I query head (some parent) body initial final trace) :
    ∀ key, key ∈ trace → NaturalMembers I parent key := by
  induction run with
  | refl => exact fun key impossible => False.elim (List.not_mem_nil impossible)
  | pop history key queued ih =>
      intro candidate released
      rcases List.mem_cons.mp released with same | earlier
      · subst candidate
        exact deletionReleaseRun_natural_queue I valid query head parent body initial _ _ shape enclosing queries natural history key queued
      · exact ih candidate earlier

/-- Bind real returns for EVERY visited or released parent write to the
actual frozen-helper initial scan and total source normal-branch execution.
The computed enclosing destination is derived, not assumed correct. -/
theorem executeSourceDeletionNormal_returns (I : CollapseInputs V) (valid : ValidInput I) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let initial := initializeDeletionSweep I query head head headers [] remaining
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∃ iterations pops trace, DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ pops + trace.length ≤ I.vertices.length ∧
      (∀ key, key ∈ ascent.state.body ++ trace → ∀ parent, final.headers key = some parent → NaturalMembers I parent key) := by
  dsimp only
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  let initial := initializeDeletionSweep I query head head headers [] remaining
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  have queries : ∀ source, query source = findLoopHead I.jungle initial.headers (deletionSweepShape_strict shape.sweep) source head := fun _ => rfl
  have natural : ∀ key, key ∈ initial.queue → NaturalMembers I head key :=
    deletionSweepSeeds_natural I valid headers (deletionSweepShape_strict shape.sweep) proper query head head [] (ancestor_refl I.jungle head) queries
  have emptyReturned : DeletionSweepReturned I initial := by
    intro key parent impossible
    exact False.elim (List.not_mem_nil impossible)
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  have residual := (deletionAscentRun_residual shape run).1
  have geometry := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ (deletionAscentRun_release_chain shape run)
  have returned := deletionAscentRun_returned I valid query head head initial _ iterations pops shape queries natural emptyReturned run
  have pendingNatural := deletionAscentRun_pending_destination_natural I valid query head head initial _ iterations pops shape queries natural run
  have currentQueries : ∀ source, query source = findLoopHead I.jungle _ (deletionReleaseShape_strict residual) source head := by
    intro source
    exact (queries source).trans (deletionAscentRun_query_frame I query head head initial _ iterations pops shape run source).symm
  refine ⟨iterations, pops, trace, run, release, empty, popsBound, ?_⟩
  intro key captured parent link
  rcases List.mem_append.mp captured with visited | released
  · have frame := deletionReleaseRun_body_header_frame residual geometry release key visited
    exact returned key parent visited (frame.symm.trans link)
  · have assigned := deletionReleaseRun_released_header release key released
    have destination := assigned.symm.trans link
    have above : I.jungle.Anc parent head := by
      rcases geometry with absent | ⟨other, present, ancestor⟩
      · have impossible : (none : Option V) = some parent := absent.symm.trans destination
        contradiction
      · have same := Option.some.inj (present.symm.trans destination)
        subst other
        exact ancestor
    have parentRun := release
    rw [destination] at parentRun
    exact deletionReleaseRun_released_natural I valid query head parent _ _ _ trace residual above currentQueries
      (pendingNatural parent destination) parentRun key released


/-- The complete source normal-branch result has proper decreasing header
links, derived from its actual ascent and release runs. -/
theorem executeSourceDeletionNormal_strict (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    StrictHeaders I.jungle (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers := by
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  have residual := (deletionAscentRun_residual shape run).1
  have geometry := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ (deletionAscentRun_release_chain shape run)
  exact deletionReleaseShape_strict (deletionReleaseRun_shape residual geometry release)

theorem executeSourceDeletionNormal_query_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) (source : V) :
    findLoopHead I.jungle (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers
      (executeSourceDeletionNormal_strict I registered head headers remaining proper guarded notStop) source head =
      findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head := by
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  exact findLoopHead_frozen_query_update I.jungle headers _ _ _ head frozen source

theorem executeSourceDeletionNormal_cache_frame (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining))
    (cache : V → Option V) (valid : QueryCacheValid I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) head cache) :
    QueryCacheValid I.jungle (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers
      (executeSourceDeletionNormal_strict I registered head headers remaining proper guarded notStop) head cache := by
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  exact queryCache_frozen_update I.jungle headers _ _ _ head cache valid frozen

/-- Whole current R2 for the literal source frozen-helper normal branch;
no desired new forest or correct enclosing-header contract is an input. -/
theorem executeSourceDeletionNormal_dominance_nested (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining))
    (maintained : MaintainedState V) (initialHeaders : maintained.headers = headers) (r2 : DominanceNested I maintained) :
    DominanceNested I { maintained with headers := (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers } := by
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, unique, frozen⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  exact deletionAscentReleaseRun_dominance_nested I query head _ _ iterations pops _ trace shape run release maintained initialHeaders r2

end LNF.Reducible
