module

public import LNF.Reducible.DeletionPhysicalAscent

public section

/-! Literal ordinary release of a physical pending singleton. The source
always performs its first pop, even if its header lies above the original
selected loop. After that pop the literal predecessor filter produces the
ordinary directly-headed queue. First-shortcut semantic correctness and
full repaired TREE R1 still require separate proofs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

structure DeletionReleasePhysicalShape (J : Jungle V) (head : V) (body : List V) (state : DeletionReleaseState V) : Prop where
  proper : ∀ key parent, state.headers key = some parent → J.Anc parent key ∧ parent ≠ key
  fresh : ∀ key, key ∈ state.queue → key ∉ body
  geometry : ∀ key, key ∈ state.queue → J.Anc head key ∧ head ≠ key

omit [DecidableEq V] in
theorem deletionReleaseShape_physical {J : Jungle V} {head : V} {body : List V} {state : DeletionReleaseState V}
    (shape : DeletionReleaseShape J head body state) : DeletionReleasePhysicalShape J head body state :=
  ⟨shape.proper, shape.fresh, fun key queued => shape.proper key head (shape.guarded key queued)⟩

/-- A release assignment is proper from physical geometry alone; no old header guard is required. -/
theorem deletionHeaderWrite_physical_proper (J : Jungle V) (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → J.Anc parent key ∧ parent ≠ key)
    (head key : V) (destination : Option V) (geometry : J.Anc head key ∧ head ≠ key)
    (enclosing : DeletionReleaseDestination J head destination) :
    ∀ v parent, deletionHeaderWrite headers key destination v = some parent → J.Anc parent v ∧ parent ≠ v := by
  intro v parent link
  by_cases same : v = key
  · subst v
    simp only [deletionHeaderWrite] at link
    rcases enclosing with absent | ⟨outer, present, above⟩
    · rw [absent] at link
      contradiction
    · have equal : outer = parent := Option.some.inj (present.symm.trans link)
      subst outer
      refine ⟨ancestor_trans above geometry.1, ?_⟩
      intro same
      subst parent
      have rank := proper_ancestor_pre_lt geometry.1 geometry.2
      have weak := ((ancestor_iff_interval J key head).mp above).1
      omega
  · simp only [deletionHeaderWrite, if_neg same] at link
    exact proper v parent link

/-- A literal pop of the physical singleton leaves only directly-headed, fresh predecessor keys. -/
theorem deletionReleasePop_physical_singleton_shape (I : CollapseInputs V) (query : V → V)
    (head : V) (destination : Option V) (body : List V) (state : DeletionReleaseState V) (key : V)
    (shape : DeletionReleasePhysicalShape I.jungle head body state)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (singleton : state.queue = [key]) :
    DeletionReleaseShape I.jungle head body (deletionReleasePop I query head destination body state key) := by
  have queued : key ∈ state.queue := by rw [singleton]; exact List.mem_cons_self
  refine ⟨deletionHeaderWrite_physical_proper I.jungle state.headers shape.proper head key destination (shape.geometry key queued) enclosing, ?_, ?_⟩
  · intro candidate present
    rcases (deletionReleasePop_queue I query head destination body state key candidate).mp present with old | added
    · rw [singleton] at old
      exact False.elim (old.2 (List.mem_singleton.mp old.1))
    · exact ((deletionSweepPredKeys_mem I query head head _ body key candidate).mp added).2.1.elim id id
  · intro candidate present
    rcases (deletionReleasePop_queue I query head destination body state key candidate).mp present with old | added
    · exact shape.fresh candidate old.1
    · exact ((deletionSweepPredKeys_mem I query head head _ body key candidate).mp added).1

/-- The first physical pop also preserves frozen queries whenever its actual query has stopped. -/
theorem deletionReleasePop_physical_frozen (I : CollapseInputs V) (query : V → V)
    (head : V) (destination : Option V) (body : List V) (state : DeletionReleaseState V) (key : V)
    (enclosing : DeletionReleaseDestination I.jungle head destination)
    (stopped : ClimbStopped I.jungle state.headers head key) :
    FrozenQueryUpdate I.jungle state.headers (deletionReleasePop I query head destination body state key).headers head :=
  deletionHeaderWrite_frozen I.jungle state.headers head key destination stopped enclosing

/-- Execute the first source pop and its ordinary continuation; there is no conditional skip of unheaded keys. -/
@[expose] def executeDeletionReleasePhysicalSingleton (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleasePhysicalShape I.jungle head body state)
    (atMostOne : state.queue.length ≤ 1) : DeletionReleaseState V :=
  match choice : state.queue with
  | [] => state
  | key :: rest =>
      have restEmpty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons next tail =>
          rw [choice, List.length_cons, List.length_cons] at atMostOne
          omega
      have singleton : state.queue = [key] := by rw [choice, restEmpty]
      executeDeletionRelease I registered query head destination body enclosing different
        (deletionReleasePop I query head destination body state key)
        (deletionReleasePop_physical_singleton_shape I query head destination body state key shape enclosing singleton)

/-- On the earlier directly-headed interface, the physical executor computes the same literal release. -/
theorem executeDeletionReleasePhysicalSingleton_guarded_eq (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleasePhysicalShape I.jungle head body state)
    (oldShape : DeletionReleaseShape I.jungle head body state) (atMostOne : state.queue.length ≤ 1) :
    executeDeletionReleasePhysicalSingleton I registered query head destination body enclosing different state shape atMostOne =
      executeDeletionRelease I registered query head destination body enclosing different state oldShape := by
  rw [executeDeletionReleasePhysicalSingleton]
  split
  · rename_i empty
    exact (executeDeletionRelease_empty I registered query head destination body enclosing different state oldShape empty).symm
  · rename_i key rest choice
    have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
    rw [executeDeletionRelease_pop I registered query head destination body enclosing different state oldShape key rest choice queued]

/-- Complete literal release witness, proper final links and a finite pop bound for a physical singleton. -/
theorem executeDeletionReleasePhysicalSingleton_spec (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleasePhysicalShape I.jungle head body state)
    (atMostOne : state.queue.length ≤ 1) :
    let final := executeDeletionReleasePhysicalSingleton I registered query head destination body enclosing different state shape atMostOne
    ∃ trace, DeletionReleaseRun I query head destination body state final trace ∧ final.queue = [] ∧
      (∀ key parent, final.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key) ∧
      trace.length ≤ I.vertices.length + 1 := by
  dsimp only
  rw [executeDeletionReleasePhysicalSingleton]
  split
  · rename_i empty
    exact ⟨[], DeletionReleaseRun.refl state, empty, shape.proper, by simp⟩
  · rename_i key rest choice
    have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
    have restEmpty : rest = [] := by
      cases rest with
      | nil => rfl
      | cons next tail =>
        rw [choice, List.length_cons, List.length_cons] at atMostOne
        omega
    have singleton : state.queue = [key] := by rw [choice, restEmpty]
    have prefixShape := deletionReleasePop_physical_singleton_shape I query head destination body state key shape enclosing singleton
    obtain ⟨trace, run, empty⟩ := executeDeletionRelease_run I registered query head destination body enclosing different _ prefixShape
    refine ⟨trace ++ [key], deletionReleaseRun_trans (DeletionReleaseRun.pop (DeletionReleaseRun.refl state) key queued) run,
      empty, (deletionReleaseRun_shape prefixShape enclosing run).proper, ?_⟩
    have bound : trace.length ≤ I.vertices.length :=
      (deletionReleaseRun_trace_nodup prefixShape enclosing different run).length_le_of_subset (fun key present => registered key)
    simp only [List.length_append, List.length_singleton]
    omega

/-- The computed finite release preserves the actual frozen original-head query map. -/
theorem executeDeletionReleasePhysicalSingleton_frozen (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (destination : Option V) (body : List V)
    (enclosing : DeletionReleaseDestination I.jungle head destination) (different : destination ≠ some head)
    (state : DeletionReleaseState V) (shape : DeletionReleasePhysicalShape I.jungle head body state)
    (atMostOne : state.queue.length ≤ 1)
    (stopped : ∀ key, key ∈ state.queue → ClimbStopped I.jungle state.headers head key) :
    FrozenQueryUpdate I.jungle state.headers
      (executeDeletionReleasePhysicalSingleton I registered query head destination body enclosing different state shape atMostOne).headers head := by
  rw [executeDeletionReleasePhysicalSingleton]
  split
  · exact frozenQueryUpdate_refl I.jungle state.headers head
  · rename_i key rest choice
    have queued : key ∈ state.queue := by rw [choice]; exact List.mem_cons_self
    have restEmpty : rest = [] := by
      cases rest with
      | nil => rfl
      | cons next tail =>
        rw [choice, List.length_cons, List.length_cons] at atMostOne
        omega
    have singleton : state.queue = [key] := by rw [choice, restEmpty]
    have prefixShape := deletionReleasePop_physical_singleton_shape I query head destination body state key shape enclosing singleton
    obtain ⟨trace, run, empty⟩ := executeDeletionRelease_run I registered query head destination body enclosing different _ prefixShape
    exact frozenQueryUpdate_trans
      (deletionReleasePop_physical_frozen I query head destination body state key enclosing (stopped key queued))
      (deletionReleaseRun_frozen prefixShape enclosing run)

/-- Inner pops only remove pending entries, including multiplicities. -/
theorem deletionSweepRun_remaining_length_le {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n) :
    final.remaining.length ≤ initial.remaining.length := by
  induction run with
  | refl => exact Nat.le_refl _
  | pop history key queued ih =>
      exact Nat.le_trans (List.length_filter_le _ _) ih

/-- Reseeding never adds pending entries; the entire ascent preserves singleton size. -/
theorem deletionAscentRun_remaining_length_le {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    result.state.remaining.length ≤ initial.remaining.length := by
  induction run with
  | shortcut level state stop => exact Nat.le_refl _
  | finish_none notStop sweep empty next => exact deletionSweepRun_remaining_length_le sweep
  | finish_empty notStop sweep empty next pendingEmpty => exact deletionSweepRun_remaining_length_le sweep
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      change result.state.remaining.length ≤ swept.remaining.length at ih
      exact Nat.le_trans ih (deletionSweepRun_remaining_length_le sweep)

theorem executeDeletionAscentPhysical_release_shape (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head level : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head level initial) :
    let result := executeDeletionAscentPhysical I registered query head level initial shape
    DeletionReleasePhysicalShape I.jungle head result.state.body (deletionReleaseStateOfSweep result.state) := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head level initial shape
  have residual := deletionAscentRun_physical_residual shape run
  exact ⟨residual.1, residual.2.1, residual.2.2.1⟩

theorem executeDeletionAscentPhysical_release_destination (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head head initial) :
    DeletionReleaseDestination I.jungle head (executeDeletionAscentPhysical I registered query head head initial shape).destination := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head head initial shape
  exact deletionAscentRun_physical_destination_enclosing shape run

theorem executeDeletionAscentPhysical_release_different (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head head initial) (notStop : ¬ DeletionSweepShortcut I.jungle initial) :
    (executeDeletionAscentPhysical I registered query head head initial shape).destination ≠ some head := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head head initial shape
  exact fun same => notStop ((deletionAscentRun_physical_same_head_iff shape run).mp same)

/-- Both actual loops with a physical pending singleton, after a failed first shortcut. -/
@[expose] def executeDeletionPhysicalAscentRelease (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head head initial)
    (atMostOne : initial.remaining.length ≤ 1) (notStop : ¬ DeletionSweepShortcut I.jungle initial) : DeletionReleaseState V :=
  let ascent := executeDeletionAscentPhysical I registered query head head initial shape
  have remainingBound : ascent.state.remaining.length ≤ 1 := by
    obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head head initial shape
    exact Nat.le_trans (deletionAscentRun_remaining_length_le run) atMostOne
  executeDeletionReleasePhysicalSingleton I registered query head ascent.destination ascent.state.body
    (executeDeletionAscentPhysical_release_destination I registered query head initial shape)
    (executeDeletionAscentPhysical_release_different I registered query head initial shape notStop)
    (deletionReleaseStateOfSweep ascent.state) (executeDeletionAscentPhysical_release_shape I registered query head head initial shape) remainingBound

/-- Actual finite ascent and release traces; the final links are proper and the queue is empty. -/
theorem executeDeletionPhysicalAscentRelease_spec (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head head initial)
    (atMostOne : initial.remaining.length ≤ 1) (notStop : ¬ DeletionSweepShortcut I.jungle initial) :
    let ascent := executeDeletionAscentPhysical I registered query head head initial shape
    let final := executeDeletionPhysicalAscentRelease I registered query head initial shape atMostOne notStop
    ∃ iterations pops trace, DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ (∀ key parent, final.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key) ∧
      iterations ≤ I.jungle.pre (some head) + 1 ∧ pops ≤ I.vertices.length ∧ trace.length ≤ I.vertices.length + 1 := by
  dsimp only
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head head initial shape
  have remainingBound := Nat.le_trans (deletionAscentRun_remaining_length_le run) atMostOne
  obtain ⟨trace, release, empty, proper, bound⟩ := executeDeletionReleasePhysicalSingleton_spec I registered query head _ _
    (executeDeletionAscentPhysical_release_destination I registered query head initial shape)
    (executeDeletionAscentPhysical_release_different I registered query head initial shape notStop)
    _ (executeDeletionAscentPhysical_release_shape I registered query head head initial shape) remainingBound
  refine ⟨iterations, pops, trace, run, release, empty, proper, deletionAscentRun_physical_iterations_bound shape run, ?_, bound⟩
  have bound := deletionAscentRun_physical_pops_bound I registered shape run
  omega

/-- The physical ascent and literal singleton release preserve all frozen queries together. -/
theorem executeDeletionPhysicalAscentRelease_frozen (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head : V) (initial : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head head initial)
    (atMostOne : initial.remaining.length ≤ 1) (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (stopped : ∀ key, key ∈ initial.remaining → ClimbStopped I.jungle initial.headers head key) :
    FrozenQueryUpdate I.jungle initial.headers
      (executeDeletionPhysicalAscentRelease I registered query head initial shape atMostOne notStop).headers head := by
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered query head head initial shape
  have remainingBound := Nat.le_trans (deletionAscentRun_remaining_length_le run) atMostOne
  exact frozenQueryUpdate_trans (deletionAscentRun_physical_frozen shape run)
    (executeDeletionReleasePhysicalSingleton_frozen I registered query head _ _
      (executeDeletionAscentPhysical_release_destination I registered query head initial shape)
      (executeDeletionAscentPhysical_release_different I registered query head initial shape notStop)
      _ (executeDeletionAscentPhysical_release_shape I registered query head head initial shape) remainingBound
      (deletionAscentRun_physical_pending_stopped shape run stopped))

/-- Both literal continuation loops for the actual firstAncestorHeader back-cross selection. -/
@[expose] def executeSourceDeletionBackCrossNormal (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head)
    (notStop : let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] [query source])) : DeletionReleaseState V :=
  let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
  executeDeletionPhysicalAscentRelease I registered query head (initializeDeletionSweep I query head head headers [] [query source])
    (initializeDeletionAscent_backcross_shape I headers proper source target head backCross found)
    (by simp [initializeDeletionSweep]) notStop

/-- The selected caller computes complete source-loop witnesses and proper final links without a supplied run. -/
theorem executeSourceDeletionBackCrossNormal_spec (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head)
    (notStop : let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] [query source])) :
    let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
    let initial := initializeDeletionSweep I query head head headers [] [query source]
    let ascent := executeSourceDeletionBackCrossAscent I registered headers proper source target head backCross found
    let final := executeSourceDeletionBackCrossNormal I registered headers proper source target head backCross found notStop
    ∃ iterations pops trace, DeletionAscentRun I query head head initial ascent iterations pops ∧
      DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace ∧
      final.queue = [] ∧ (∀ key parent, final.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key) ∧
      iterations ≤ I.jungle.pre (some head) + 1 ∧ pops ≤ I.vertices.length ∧ trace.length ≤ I.vertices.length + 1 := by
  exact executeDeletionPhysicalAscentRelease_spec I registered _ head _
    (initializeDeletionAscent_backcross_shape I headers proper source target head backCross found)
    (by simp [initializeDeletionSweep]) notStop

/-- Stopped pending representatives are derived from actual findLoopHead, and the complete continuation preserves its cache. -/
theorem executeSourceDeletionBackCrossNormal_frozen (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head)
    (notStop : let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] [query source])) :
    FrozenQueryUpdate I.jungle headers
      (executeSourceDeletionBackCrossNormal I registered headers proper source target head backCross found notStop).headers head := by
  apply executeDeletionPhysicalAscentRelease_frozen I registered _ head _
    (initializeDeletionAscent_backcross_shape I headers proper source target head backCross found)
    (by simp [initializeDeletionSweep]) notStop
  intro key pending
  change key ∈ [findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head] at pending
  simp only [List.mem_singleton] at pending
  subst key
  exact (findLoopHead_correct I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head).1

end LNF.Reducible
