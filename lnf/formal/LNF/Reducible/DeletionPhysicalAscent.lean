module

public import LNF.Reducible.DeletionUnheadedTarget
import LNF.Reducible.CaptureFamilies

public section

/-! The literal outer deletion ascent with physical pending representatives.
A repaired TREE back-cross selection may have a pending key whose parent is
above the selected loop. Pending keys need not be headed at that loop. The
worklist guards and operational relation remain the literal source guards. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

structure DeletionAscentPhysicalShape (J : Jungle V) (head level : V) (state : DeletionSweepState V) : Prop where
  sweep : DeletionSweepShape J head level state
  pendingFresh : ∀ key, key ∈ state.remaining → key ∉ state.body
  pendingGeometry : ∀ key, key ∈ state.remaining → J.Anc head key ∧ head ≠ key
  chain : level = head ∨ TransitiveMembers state.headers level head

omit [DecidableEq V] in
/-- The earlier directly-headed interface is a special case of this interface. -/
theorem deletionAscentShape_physical {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (shape : DeletionAscentShape J head level state) : DeletionAscentPhysicalShape J head level state :=
  ⟨shape.sweep, shape.pendingFresh,
    fun key pending => shape.sweep.proper key head (shape.pendingGuarded key pending), shape.chain⟩

omit [DecidableEq V] in
theorem deletionAscentPhysicalShape_enclosing {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (shape : DeletionAscentPhysicalShape J head level state) : J.Anc level head := by
  rcases shape.chain with same | member
  · subst level
    exact ancestor_refl J head
  · exact reach_simulate (fun a b link => (shape.sweep.proper b a link).1) (transitive_members_reach member)

/-- Pending geometry is preserved by filtering; no pending header guard is used. -/
theorem deletionAscentPhysicalShape_after_sweep {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionSweepRun I query head level initial final n) :
    DeletionAscentPhysicalShape I.jungle head level final := by
  have enclosing := deletionAscentPhysicalShape_enclosing shape
  refine ⟨deletionSweepRun_shape enclosing shape.sweep run, ?_, ?_, ?_⟩
  · intro key pending
    exact ((deletionSweepRun_remaining_exact shape.pendingFresh run key).mp pending).2
  · intro key pending
    exact shape.pendingGeometry key ((deletionSweepRun_remaining_exact shape.pendingFresh run key).mp pending).1
  · rcases shape.chain with same | member
    · exact Or.inl same
    · exact Or.inr (deletionSweepRun_enclosing_members enclosing shape.sweep run member)

omit [DecidableEq V] in
theorem deletionAscentPhysicalShape_parent_chain {J : Jungle V} {head level parent : V} {state : DeletionSweepState V}
    (shape : DeletionAscentPhysicalShape J head level state) (link : state.headers level = some parent) :
    TransitiveMembers state.headers parent head := by
  rcases shape.chain with same | member
  · subst level
    exact TransitiveMembers.direct link
  · exact transitive_members_compose state.headers (TransitiveMembers.direct link) member

omit [DecidableEq V] in
theorem deletionAscentPhysicalShape_parent_rank {J : Jungle V} {head level parent : V} {state : DeletionSweepState V}
    (shape : DeletionAscentPhysicalShape J head level state) (link : state.headers level = some parent) :
    J.pre (some parent) < J.pre (some level) :=
  proper_ancestor_pre_lt (shape.sweep.proper level parent link).1 (shape.sweep.proper level parent link).2

theorem deletionAscentPhysicalShape_parent {I : CollapseInputs V} {query : V → V} {head level parent : V}
    {state : DeletionSweepState V} (shape : DeletionAscentPhysicalShape I.jungle head level state)
    (link : state.headers level = some parent) :
    DeletionAscentPhysicalShape I.jungle head parent (deletionAscentReseed I query head parent state) :=
  ⟨initializeDeletionSweep_shape I query head parent state.headers state.body state.remaining shape.sweep.proper shape.sweep.bodyNodup,
    shape.pendingFresh, shape.pendingGeometry, Or.inr (deletionAscentPhysicalShape_parent_chain (state := state) shape link)⟩

theorem deletionAscentPhysicalShape_execute_sweep (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head level state) :
    DeletionAscentPhysicalShape I.jungle head level
      (executeDeletionSweep I registered query head level (deletionAscentPhysicalShape_enclosing shape) state shape.sweep) := by
  obtain ⟨n, run, _⟩ := executeDeletionSweep_run I registered query head level (deletionAscentPhysicalShape_enclosing shape) state shape.sweep
  exact deletionAscentPhysicalShape_after_sweep shape run

/-- The source program with a broader proof interface and the same parent-read recursion. -/
@[expose] def executeDeletionAscentPhysical (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head level state) : DeletionAscentResult V :=
  if deletionAscentShortcut I.jungle state = true then
    ⟨some level, state⟩
  else
    let swept := executeDeletionSweep I registered query head level (deletionAscentPhysicalShape_enclosing shape) state shape.sweep
    let sweptShape := deletionAscentPhysicalShape_execute_sweep I registered query head level state shape
    match next : swept.headers level with
    | none => ⟨none, swept⟩
    | some parent =>
        if swept.remaining = [] then
          ⟨some parent, swept⟩
        else
          executeDeletionAscentPhysical I registered query head parent (deletionAscentReseed I query head parent swept)
            (deletionAscentPhysicalShape_parent sweptShape next)
termination_by I.jungle.pre (some level)
decreasing_by
  exact deletionAscentPhysicalShape_parent_rank sweptShape next

/-- Refinement of the SAME literal operational relation, with no promised completion. -/
theorem executeDeletionAscentPhysical_run (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (shape : DeletionAscentPhysicalShape I.jungle head level state) :
    ∃ iterations pops, DeletionAscentRun I query head level state
      (executeDeletionAscentPhysical I registered query head level state shape) iterations pops := by
  rw [executeDeletionAscentPhysical]
  split
  · rename_i stop
    exact ⟨1, 0, DeletionAscentRun.shortcut level state ((deletionAscentShortcut_iff I.jungle state).mp stop)⟩
  · rename_i notStop
    have noShortcut : ¬ DeletionSweepShortcut I.jungle state :=
      fun accepted => notStop ((deletionAscentShortcut_iff I.jungle state).mpr accepted)
    dsimp only
    obtain ⟨n, sweep, empty⟩ := executeDeletionSweep_run I registered query head level (deletionAscentPhysicalShape_enclosing shape) state shape.sweep
    split
    · rename_i next
      exact ⟨1, n, DeletionAscentRun.finish_none noShortcut sweep empty next⟩
    · rename_i parent next
      split
      · rename_i pendingEmpty
        exact ⟨1, n, DeletionAscentRun.finish_empty noShortcut sweep empty next pendingEmpty⟩
      · rename_i pendingNonempty
        obtain ⟨iterations, pops, tail⟩ := executeDeletionAscentPhysical_run I registered query head parent _
          (deletionAscentPhysicalShape_parent (deletionAscentPhysicalShape_execute_sweep I registered query head level state shape) next)
        exact ⟨1 + iterations, n + pops,
          DeletionAscentRun.ascend noShortcut sweep empty next pendingNonempty tail⟩
termination_by I.jungle.pre (some level)
decreasing_by
  exact deletionAscentPhysicalShape_parent_rank (deletionAscentPhysicalShape_execute_sweep I registered query head level state shape) (by assumption)

/-- The broader interface computes exactly the earlier executable whenever its narrower guard holds. -/
theorem executeDeletionAscentPhysical_guarded_eq (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (oldShape : DeletionAscentShape I.jungle head level state)
    (physicalShape : DeletionAscentPhysicalShape I.jungle head level state) :
    executeDeletionAscentPhysical I registered query head level state physicalShape =
      executeDeletionAscent I registered query head level state oldShape := by
  rw [executeDeletionAscentPhysical, executeDeletionAscent]
  split
  · rfl
  · dsimp only
    split
    · rename_i next
      split
      · rfl
      · rename_i other otherNext
        have impossible : (none : Option V) = some other := next.symm.trans otherNext
        contradiction
    · rename_i parent next
      split
      · split
        · rename_i absent
          have impossible : (some parent : Option V) = none := next.symm.trans absent
          contradiction
        · rename_i other otherNext
          have same : parent = other := Option.some.inj (next.symm.trans otherNext)
          subst other
          rfl
      · split
        · rename_i absent
          have impossible : (some parent : Option V) = none := next.symm.trans absent
          contradiction
        · rename_i other otherNext
          have same : parent = other := Option.some.inj (next.symm.trans otherNext)
          subst other
          exact executeDeletionAscentPhysical_guarded_eq I registered query head parent _
            (deletionAscentShape_parent (query := query) (deletionAscentShape_execute_sweep I registered query head level state oldShape) next)
            (deletionAscentPhysicalShape_parent (query := query) (deletionAscentPhysicalShape_execute_sweep I registered query head level state physicalShape) next)
termination_by I.jungle.pre (some level)
decreasing_by
  exact deletionAscentShape_parent_rank (deletionAscentShape_execute_sweep I registered query head level state oldShape) (by assumption)

/-- Every actual order preserves proper links, fresh physical pending keys, and body uniqueness. -/
theorem deletionAscentRun_physical_residual {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    (∀ key parent, result.state.headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key) ∧
    (∀ key, key ∈ result.state.remaining → key ∉ result.state.body) ∧
    (∀ key, key ∈ result.state.remaining → I.jungle.Anc head key ∧ head ≠ key) ∧
    result.state.body.Nodup := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      exact ⟨shape.sweep.proper, shape.pendingFresh, shape.pendingGeometry, shape.sweep.bodyNodup⟩
  | finish_none notStop sweep empty next =>
      intro shape
      have sweptShape := deletionAscentPhysicalShape_after_sweep shape sweep
      exact ⟨sweptShape.sweep.proper, sweptShape.pendingFresh, sweptShape.pendingGeometry, sweptShape.sweep.bodyNodup⟩
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      have sweptShape := deletionAscentPhysicalShape_after_sweep shape sweep
      exact ⟨sweptShape.sweep.proper, sweptShape.pendingFresh, sweptShape.pendingGeometry, sweptShape.sweep.bodyNodup⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact ih (deletionAscentPhysicalShape_parent (deletionAscentPhysicalShape_after_sweep shape sweep) next)

theorem deletionAscentRun_physical_release_chain {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    DeletionReleaseHeaderChain result.state.headers head result.destination := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      refine Or.inr ⟨level, rfl, ?_⟩
      rcases shape.chain with same | member
      · subst level
        exact Reach.refl
      · exact transitive_members_reach member
  | finish_none notStop sweep empty next =>
      intro shape
      exact Or.inl rfl
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact Or.inr ⟨_, rfl, transitive_members_reach
        (deletionAscentPhysicalShape_parent_chain (deletionAscentPhysicalShape_after_sweep shape sweep) next)⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact ih (deletionAscentPhysicalShape_parent (deletionAscentPhysicalShape_after_sweep shape sweep) next)

theorem deletionAscentRun_physical_destination_enclosing {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    DeletionReleaseDestination I.jungle level result.destination := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      exact Or.inr ⟨level, rfl, ancestor_refl I.jungle level⟩
  | finish_none notStop sweep empty next =>
      intro shape
      exact Or.inl rfl
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact Or.inr ⟨_, rfl, ((deletionAscentPhysicalShape_after_sweep shape sweep).sweep.proper _ _ next).1⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      have sweptShape := deletionAscentPhysicalShape_after_sweep shape sweep
      rcases ih (deletionAscentPhysicalShape_parent sweptShape next) with absent | ⟨parent, destination, above⟩
      · exact Or.inl absent
      · exact Or.inr ⟨parent, destination, ancestor_trans above (sweptShape.sweep.proper _ _ next).1⟩

theorem deletionAscentRun_physical_iterations_bound {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    iterations ≤ I.jungle.pre (some level) + 1 := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape; omega
  | finish_none notStop sweep empty next => intro shape; omega
  | finish_empty notStop sweep empty next pendingEmpty => intro shape; omega
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      have sweptShape := deletionAscentPhysicalShape_after_sweep shape sweep
      have rank := deletionAscentPhysicalShape_parent_rank sweptShape next
      have bound := ih (deletionAscentPhysicalShape_parent sweptShape next)
      omega

theorem deletionAscentRun_physical_outer_header_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (key : V) (earlier : I.jungle.pre (some key) ≤ I.jungle.pre (some head)) :
    result.state.headers key = initial.headers key := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape; rfl
  | finish_none notStop sweep empty next =>
      intro shape
      exact deletionSweepRun_outer_header_frame (deletionAscentPhysicalShape_enclosing shape) shape.sweep sweep key earlier
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact deletionSweepRun_outer_header_frame (deletionAscentPhysicalShape_enclosing shape) shape.sweep sweep key earlier
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact (ih (deletionAscentPhysicalShape_parent (deletionAscentPhysicalShape_after_sweep shape sweep) next)).trans
        (deletionSweepRun_outer_header_frame (deletionAscentPhysicalShape_enclosing shape) shape.sweep sweep key earlier)

theorem deletionAscentRun_physical_frozen {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    FrozenQueryUpdate I.jungle initial.headers result.state.headers head := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape; exact frozenQueryUpdate_refl I.jungle state.headers head
  | finish_none notStop sweep empty next =>
      intro shape
      exact deletionSweepRun_frozen (deletionAscentPhysicalShape_enclosing shape) shape.sweep sweep
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact deletionSweepRun_frozen (deletionAscentPhysicalShape_enclosing shape) shape.sweep sweep
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact frozenQueryUpdate_trans
        (deletionSweepRun_frozen (deletionAscentPhysicalShape_enclosing shape) shape.sweep sweep)
        (ih (deletionAscentPhysicalShape_parent (deletionAscentPhysicalShape_after_sweep shape sweep) next))

theorem deletionAscentRun_physical_members_old {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∀ outer key, TransitiveMembers result.state.headers outer key → TransitiveMembers initial.headers outer key := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape outer key member; exact member
  | finish_none notStop sweep empty next =>
      intro shape
      exact deletionSweepRun_members_old (deletionAscentPhysicalShape_enclosing shape) shape.sweep shape.chain sweep
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact deletionSweepRun_members_old (deletionAscentPhysicalShape_enclosing shape) shape.sweep shape.chain sweep
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape outer key member
      exact deletionSweepRun_members_old (deletionAscentPhysicalShape_enclosing shape) shape.sweep shape.chain sweep outer key
        (ih (deletionAscentPhysicalShape_parent (deletionAscentPhysicalShape_after_sweep shape sweep) next) outer key member)

theorem deletionAscentRun_physical_pops_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    {query : V → V} {head level : V} {initial : DeletionSweepState V}
    {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    initial.body.length + pops ≤ I.vertices.length := by
  have unique := (deletionAscentRun_physical_residual shape run).2.2.2
  have bound : result.state.body.length ≤ I.vertices.length :=
    unique.length_le_of_subset (fun key present => registered key)
  have length := deletionAscentRun_body_length run
  omega

/-- Physical initialization uses the actual back-source scan, an empty body and the supplied pending list. -/
theorem initializeDeletionAscent_physical_shape (I : CollapseInputs V) (query : V → V) (head : V)
    (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (geometry : ∀ key, key ∈ remaining → I.jungle.Anc head key ∧ head ≠ key) :
    DeletionAscentPhysicalShape I.jungle head head (initializeDeletionSweep I query head head headers [] remaining) :=
  ⟨initializeDeletionSweep_shape I query head head headers [] remaining proper (by simp),
    by simp [initializeDeletionSweep], geometry, Or.inl rfl⟩

omit [DecidableEq V] in
/-- A climb cannot cross the requested physical subtree boundary. -/
theorem climbRun_strict_subtree {J : Jungle V} {headers : V → Option V} {head source result : V} {n : Nat}
    (links : ∀ key parent, headers key = some parent → J.Anc parent key)
    (run : ClimbRun J headers head source result n)
    (below : J.Anc head source) (different : head ≠ source) : J.Anc head result ∧ head ≠ result := by
  revert below different
  induction run with
  | stop stopped => exact fun below different => ⟨below, different⟩
  | @step key parent result n current continues rest ih =>
      intro below different
      have notAbove : ¬ J.Anc parent head := fun above => continues ((ancestor_iff_interval J parent head).mp above)
      have contains : J.Anc head parent := by
        rcases ancestor_comparable J below (links key parent current) with inside | above
        · exact inside
        · exact False.elim (notAbove above)
      have distinct : head ≠ parent := by
        intro same
        subst parent
        exact notAbove (ancestor_refl J head)
      exact ih contains distinct

omit [DecidableEq V] in
/-- The actual frozen query is physically below h, even when its parent is above h. -/
theorem findLoopHead_strict_subtree (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ key parent, headers key = some parent → J.Anc parent key)
    (head source : V) (below : J.Anc head source) (different : head ≠ source) :
    J.Anc head (findLoopHead J headers strict source head) ∧ head ≠ findLoopHead J headers strict source head := by
  obtain ⟨n, run, bound⟩ := findLoopHead_run J headers strict source head
  exact climbRun_strict_subtree links run below different

omit [DecidableEq V] in
/-- Literal back-cross selection rules out selecting the source itself. -/
theorem firstAncestorHeader_backcross_source_geometry (J : Jungle V) (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → J.Anc parent key ∧ parent ≠ key)
    (source target head : V)
    (backCross : sourceDeletionBackCross J source target = true)
    (found : firstAncestorHeader J headers (deletionAscent_initial_strict J headers proper) source target = some head) :
    J.Anc head source ∧ head ≠ source := by
  have chosen := firstAncestorHeader_found J headers (deletionAscent_initial_strict J headers proper) source target head found
  refine ⟨chosen.2, ?_⟩
  intro same
  have contains := transitive_members_ancestor_of_links J headers (fun key parent link => (proper key parent link).1) chosen.1
  rw [same] at contains
  exact (sourceDeletionBackCross_geometry J source target backCross).2.1 contains

/-- The literal firstAncestorHeader/frozen-query pending singleton has the broader shape. -/
theorem initializeDeletionAscent_backcross_shape (I : CollapseInputs V) (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head) :
    let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
    DeletionAscentPhysicalShape I.jungle head head (initializeDeletionSweep I query head head headers [] [query source]) := by
  dsimp only
  have sourceGeometry := firstAncestorHeader_backcross_source_geometry I.jungle headers proper source target head backCross found
  apply initializeDeletionAscent_physical_shape I _ head headers _ proper
  intro key present
  simp only [List.mem_singleton] at present
  subst key
  exact findLoopHead_strict_subtree I.jungle headers (deletionAscent_initial_strict I.jungle headers proper)
    (fun key parent link => (proper key parent link).1) head source sourceGeometry.1 sourceGeometry.2

/-- Execute the actual selected back-cross ascent without assuming direct source membership at h. -/
@[expose] def executeSourceDeletionBackCrossAscent (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head) :
    DeletionAscentResult V :=
  let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
  executeDeletionAscentPhysical I registered query head head (initializeDeletionSweep I query head head headers [] [query source])
    (initializeDeletionAscent_backcross_shape I headers proper source target head backCross found)

/-- Operational completion and finite outer/pop bounds for the actual back-cross selection. -/
theorem executeSourceDeletionBackCrossAscent_spec (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (source target head : V) (backCross : sourceDeletionBackCross I.jungle source target = true)
    (found : firstAncestorHeader I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source target = some head) :
    let query := fun key => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) key head
    let initial := initializeDeletionSweep I query head head headers [] [query source]
    let result := executeSourceDeletionBackCrossAscent I registered headers proper source target head backCross found
    ∃ iterations pops, DeletionAscentRun I query head head initial result iterations pops ∧
      iterations ≤ I.jungle.pre (some head) + 1 ∧ pops ≤ I.vertices.length ∧
      DeletionReleaseDestination I.jungle head result.destination ∧ result.state.body.Nodup := by
  dsimp only
  have shape := initializeDeletionAscent_backcross_shape I headers proper source target head backCross found
  obtain ⟨iterations, pops, run⟩ := executeDeletionAscentPhysical_run I registered _ head head _ shape
  refine ⟨iterations, pops, run, deletionAscentRun_physical_iterations_bound shape run, ?_,
    deletionAscentRun_physical_destination_enclosing shape run, (deletionAscentRun_physical_residual shape run).2.2.2⟩
  have bound := deletionAscentRun_physical_pops_bound I registered shape run
  simpa only [initializeDeletionSweep, List.length_nil, Nat.zero_add] using bound

theorem deletionAscentRun_physical_dominance_nested (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (result : DeletionAscentResult V) (iterations pops : Nat)
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (maintained : MaintainedState V) (headers : maintained.headers = initial.headers)
    (r2 : DominanceNested I maintained) :
    DominanceNested I { maintained with headers := result.state.headers } := by
  have upper := deletionAscentRun_physical_members_old shape run
  have residual := (deletionAscentRun_physical_residual shape run).1
  refine ⟨?_, ?_, ?_⟩
  · intro h v member
    apply r2.dominance h v
    rw [headers]
    exact upper h v member
  · intro v p link
    exact (residual v p link).1
  · intro h v member
    apply r2.intervals h v
    rw [headers]
    exact upper h v member

theorem deletionAscentRun_physical_destination_strict {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    result.destination = none ∨ ∃ parent, result.destination = some parent ∧
      I.jungle.pre (some parent) < I.jungle.pre (some level) := by
  cases run with
  | shortcut level state accepted => exact False.elim (notStop accepted)
  | finish_none failed sweep empty next => exact Or.inl rfl
  | finish_empty failed sweep empty next pendingEmpty =>
      exact Or.inr ⟨_, rfl, deletionAscentPhysicalShape_parent_rank (deletionAscentPhysicalShape_after_sweep shape sweep) next⟩
  | ascend failed sweep empty next pendingNonempty tail =>
      have sweptShape := deletionAscentPhysicalShape_after_sweep shape sweep
      have rank := deletionAscentPhysicalShape_parent_rank sweptShape next
      rcases deletionAscentRun_physical_destination_enclosing (deletionAscentPhysicalShape_parent sweptShape next) tail with
        absent | ⟨parent, present, above⟩
      · exact Or.inl absent
      · exact Or.inr ⟨parent, present, Nat.lt_of_le_of_lt ((ancestor_iff_interval I.jungle _ _).mp above).1 rank⟩

theorem deletionAscentRun_physical_same_head_iff {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial result iterations pops) :
    result.destination = some head ↔ DeletionSweepShortcut I.jungle initial := by
  constructor
  · intro same
    by_cases stop : DeletionSweepShortcut I.jungle initial
    · exact stop
    · rcases deletionAscentRun_physical_destination_strict shape stop run with absent | ⟨parent, present, rank⟩
      · have impossible : (none : Option V) = some head := absent.symm.trans same
        contradiction
      · have equal : parent = head := Option.some.inj (present.symm.trans same)
        subst parent
        exact False.elim (Nat.lt_irrefl _ rank)
  · intro stop
    exact congrArg DeletionAscentResult.destination (deletionAscentRun_shortcut_result stop run).1

/-- Frozen-query writes preserve the stopped status of every surviving pending key. -/
theorem deletionAscentRun_physical_pending_stopped {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentPhysicalShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (stopped : ∀ key, key ∈ initial.remaining → ClimbStopped I.jungle initial.headers head key) :
    ∀ key, key ∈ result.state.remaining → ClimbStopped I.jungle result.state.headers head key := by
  intro key pending
  have original := (deletionAscentRun_remaining_exact shape.pendingFresh run key).mp pending
  rcases deletionAscentRun_physical_frozen shape run key with same | changed
  · unfold ClimbStopped
    rw [← same]
    exact stopped key original.1
  · exact changed.2

end LNF.Reducible
