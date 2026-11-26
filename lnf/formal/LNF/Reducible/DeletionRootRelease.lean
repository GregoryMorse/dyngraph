module

public import LNF.Reducible.DeletionReleaseGroups
import LNF.Reducible.Deletion
import LNF.Reducible.DeletionSweepGroups
import LNF.Reducible.Parent

public section

/-! Complete current header-family semantics for root common-header deletion
following the actual first sweep and actual NONE release. The finite release
closure's graph meaning is proved from old execution, actual source paths and
computed NCA. Current oracle acceptance is derived from old HU. Types/counts,
other enclosing levels and tree-repair groups remain caller obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Exactly the direct-link effect of pruning selected children of a root.
This is a relational specification, not an oracle-driven implementation. -/
abbrev RootReleaseEdges (old updated : V → Option V) (head : V) (keep : V → Prop) : Prop :=
  ∀ key parent, updated key = some parent ↔ old key = some parent ∧ (parent ≠ head ∨ keep key)

omit [DecidableEq V] in
theorem rootReleaseEdges_members_old {old updated : V → Option V} {head : V} {keep : V → Prop}
    (frame : RootReleaseEdges old updated head keep) {outer key : V}
    (member : TransitiveMembers updated outer key) : TransitiveMembers old outer key := by
  induction member with
  | direct link => exact TransitiveMembers.direct ((frame _ _).mp link).1
  | inner prior link ih => exact TransitiveMembers.inner ih ((frame _ _).mp link).1

omit [DecidableEq V] in
theorem header_root_member_ne {headers : V → Option V} {head outer key : V}
    (root : headers head = none) (member : TransitiveMembers headers outer key) : key ≠ head := by
  intro same
  subst key
  obtain ⟨parent, link⟩ := transitive_members_has_parent headers member
  rw [root] at link
  contradiction

omit [DecidableEq V] in
/-- Pruning direct root children preserves every other entire header family. -/
theorem rootReleaseEdges_nonhead_members {old updated : V → Option V} {head : V} {keep : V → Prop}
    (root : old head = none) (frame : RootReleaseEdges old updated head keep)
    (outer : V) (different : outer ≠ head) (key : V) :
    TransitiveMembers updated outer key ↔ TransitiveMembers old outer key := by
  constructor
  · exact rootReleaseEdges_members_old frame
  · intro member
    induction member with
    | direct link => exact TransitiveMembers.direct ((frame _ _).mpr ⟨link, Or.inl different⟩)
    | inner prior link ih =>
        exact TransitiveMembers.inner ih ((frame _ _).mpr ⟨link, Or.inl (header_root_member_ne root prior)⟩)

omit [DecidableEq V] in
/-- The entire retained root family is exactly the union of retained
children and ALL their unchanged inherited groups. -/
theorem rootReleaseEdges_root_members {old updated : V → Option V} {head : V} {keep : V → Prop}
    (root : old head = none) (frame : RootReleaseEdges old updated head keep) (v : V) :
    TransitiveMembers updated head v ↔
      ∃ key, old key = some head ∧ keep key ∧ (v = key ∨ TransitiveMembers old key v) := by
  constructor
  · intro member
    induction member with
    | @direct v link =>
        have kept := (frame v head).mp link
        exact ⟨v, kept.1, kept.2.resolve_left (fun same => same rfl), Or.inl rfl⟩
    | @inner parent v prior link ih =>
        obtain ⟨key, headed, kept, group⟩ := ih
        refine ⟨key, headed, kept, Or.inr ?_⟩
        have oldLink := ((frame _ _).mp link).1
        rcases group with same | member
        · subst parent
          exact TransitiveMembers.direct oldLink
        · exact TransitiveMembers.inner member oldLink
  · rintro ⟨key, headed, kept, group⟩
    have newLink := (frame key head).mpr ⟨headed, Or.inr kept⟩
    rcases group with same | member
    · subst v
      exact TransitiveMembers.direct newLink
    · have different : key ≠ head := by
        intro same
        subst key
        rw [root] at headed
        contradiction
      have newGroup := (rootReleaseEdges_nonhead_members root frame key different v).mpr member
      exact transitive_members_compose updated (TransitiveMembers.direct newLink) newGroup

/-- No other header can be common to both endpoints when the computed
nearest common header has no containing header. -/
theorem nearestCommonHeader_root_not_common (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target head : V)
    (found : nearestCommonHeader J headers strict source target = some head) (root : headers head = none)
    (outer : V) (different : outer ≠ head) :
    ¬ (Reach (HeaderEdge headers) outer source ∧ Reach (HeaderEdge headers) outer target) := by
  intro common
  have above := nearestCommonHeader_nearest J headers strict source target head found common.1 common.2
  cases above with
  | refl => exact different rfl
  | tail history link =>
      change headers head = some _ at link
      rw [root] at link
      contradiction

/-- The exact direct-link frame is derived from ACTUAL completed sweep and
release histories and the proved all-and-only leaver closure. -/
theorem common_header_first_none_release_edges (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    {swept : DeletionSweepState V} {n : Nat}
    (sweep : DeletionSweepRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
        [findLoopHead I.jungle state.headers strict source head]) swept n)
    (sweepEmpty : swept.queue = []) {final : DeletionReleaseState V} {trace : List V}
    (release : DeletionReleaseRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head none swept.body (deletionReleaseStateOfSweep swept) final trace)
    (releaseEmpty : final.queue = []) :
    RootReleaseEdges state.headers final.headers head (NaturalMembers (withBackEdge I source target false) head) := by
  classical
  let current := withBackEdge I source target false
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  have proper := (collapse_stage_invariant I registered unique success).links
  have shape := initializeDeletionSweep_shape current query head head state.headers [] [query source] proper (by simp)
  have headers := deletionInitialSweepRun_headers_frame current query head state.headers [query source] shape sweep sweepEmpty
  have closure := common_header_first_release_closure_exact I valid registered unique success strict source target head found outside notTree sweep sweepEmpty
  have different : (none : Option V) ≠ some head := by intro impossible; contradiction
  intro key parent
  have assignments := deletionReleaseRun_headers_exact different release releaseEmpty key
  constructor
  · intro link
    have outsideClosure : ¬ DeletionReleaseClosure current query head swept.body (deletionReleaseStateOfSweep swept) key := by
      intro captured
      have absent := assignments.1 captured
      rw [absent] at link
      contradiction
    have oldLink : state.headers key = some parent := by
      have unchanged := assignments.2 outsideClosure
      change final.headers key = swept.headers key at unchanged
      rw [headers] at unchanged
      exact unchanged.symm.trans link
    refine ⟨oldLink, ?_⟩
    by_cases same : parent = head
    · subst parent
      right
      by_cases natural : NaturalMembers current head key
      · exact natural
      · exact False.elim (outsideClosure ((closure key).mpr ⟨oldLink, natural⟩))
    · exact Or.inl same
  · rintro ⟨oldLink, kept⟩
    have outsideClosure : ¬ DeletionReleaseClosure current query head swept.body (deletionReleaseStateOfSweep swept) key := by
      intro captured
      have lost := (closure key).mp captured
      have same : parent = head := Option.some.inj (oldLink.symm.trans lost.1)
      rcases kept with different | natural
      · exact different same
      · exact lost.2 natural
    have unchanged := assignments.2 outsideClosure
    change final.headers key = swept.headers key at unchanged
    rw [headers] at unchanged
    exact unchanged.trans oldLink

/-- ALL current families, including whole inherited groups, are exact after
actual root-head sweep and NONE release. No desired current forest or oracle
is supplied, and arbitrary completed source pop orders are covered. -/
theorem common_header_root_none_release_members_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head) (root : state.headers head = none)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    {swept : DeletionSweepState V} {n : Nat}
    (sweep : DeletionSweepRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
        [findLoopHead I.jungle state.headers strict source head]) swept n)
    (sweepEmpty : swept.queue = []) {final : DeletionReleaseState V} {trace : List V}
    (release : DeletionReleaseRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head none swept.body (deletionReleaseStateOfSweep swept) final trace)
    (releaseEmpty : final.queue = []) (outer v : V) :
    TransitiveMembers final.headers outer v ↔ NaturalMembers (withBackEdge I source target false) outer v := by
  have frame := common_header_first_none_release_edges I valid registered unique success strict source target head found outside notTree sweep sweepEmpty release releaseEmpty
  by_cases same : outer = head
  · subst outer
    have group := common_header_initial_sweep_run_groups_exact I valid registered unique success strict source target head found notTree
      [findLoopHead I.jungle state.headers strict source head] sweep sweepEmpty v
    have boundary := fixedDeletion_entries_back I valid registered unique success source target
    have proper := (collapse_stage_invariant I registered unique success).links
    have bodyExact := deletionInitialSweepRun_body_exact (withBackEdge I source target false)
      (withEdge_remove_non_tree_valid I valid source target notTree) registered _ head state.headers proper strict boundary.1 boundary.2
      (fun _ => rfl) [findLoopHead I.jungle state.headers strict source head] sweep sweepEmpty
    constructor
    · intro member
      obtain ⟨key, headed, natural, inherited⟩ := (rootReleaseEdges_root_members root frame v).mp member
      exact group.mp ⟨key, (bodyExact key).mpr ⟨headed, natural⟩, inherited⟩
    · intro natural
      obtain ⟨key, visited, inherited⟩ := group.mpr natural
      have kept := (bodyExact key).mp visited
      exact (rootReleaseEdges_root_members root frame v).mpr ⟨key, kept.1, kept.2, inherited⟩
  · have unchanged := rootReleaseEdges_nonhead_members root frame outer same v
    have natural := header_not_common_natural_remove I registered unique success source target outer
      (nearestCommonHeader_root_not_common I.jungle state.headers strict source target head found root outer same) v
    exact unchanged.trans ⟨fun member => natural.mpr (collapse_members_return I valid registered unique success member),
      fun member => natural_members_captured I registered unique success (natural.mp member)⟩

/-- Current acceptance and complete immediate-header equality follow from
old HU and the proved actual all-and-only root release families. -/
theorem common_header_root_none_release_headers_oracle (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head) (root : state.headers head = none)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    {swept : DeletionSweepState V} {n : Nat}
    (sweep : DeletionSweepRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head
      (initializeDeletionSweep (withBackEdge I source target false)
        (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
        [findLoopHead I.jungle state.headers strict source head]) swept n)
    (sweepEmpty : swept.queue = []) {final : DeletionReleaseState V} {trace : List V}
    (release : DeletionReleaseRun (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head none swept.body (deletionReleaseStateOfSweep swept) final trace)
    (releaseEmpty : final.queue = []) :
    ∃ oracle, collapse (withBackEdge I source target false) = some oracle ∧ final.headers = oracle.headers := by
  let current := withBackEdge I source target false
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have oldHU := (j_reducible_iff_augmented_hu I valid registered unique).mp ⟨state, success⟩
  have currentHU := hu_under_deletion (withEdge_remove_graph_subset I source target) oldHU
  obtain ⟨oracle, oracleRun⟩ := (j_reducible_iff_augmented_hu current currentValid registered unique).mpr currentHU
  have proper := (collapse_stage_invariant I registered unique success).links
  have initialShape := initializeDeletionSweep_shape current
    (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers []
    [findLoopHead I.jungle state.headers strict source head] proper (by simp)
  have sourceHeaded := nearestCommonHeader_guard_of_outside I.jungle state.headers strict
    (fun key parent link => (proper key parent link).1) source target head outside found
  have pendingGuard : ∀ key, key ∈ [findLoopHead I.jungle state.headers strict source head] → state.headers key = some head := by
    intro key present
    have same := List.mem_singleton.mp present
    subst key
    exact sourceHeaded
  have residual := deletionReleaseShape_of_sweep_run (I := current) (ancestor_refl I.jungle head) initialShape
    (by intro key _; exact List.not_mem_nil) pendingGuard sweep
  have finalStrict := deletionReleaseShape_strict (deletionReleaseRun_shape residual (Or.inl rfl) release)
  have oracleProper := (collapse_stage_invariant current registered unique oracleRun).links
  refine ⟨oracle, oracleRun, header_family_ext I.jungle final.headers oracle.headers
    (fun p v link => finalStrict v p link)
    (fun p v link => proper_ancestor_pre_lt (oracleProper v p link).1 (oracleProper v p link).2) ?_⟩
  intro outer v
  exact (common_header_root_none_release_members_exact I valid registered unique success strict source target head found root outside notTree
    sweep sweepEmpty release releaseEmpty outer v).trans
    ⟨natural_members_captured current registered unique oracleRun,
      collapse_members_return current currentValid registered unique oracleRun⟩

/-- A root start whose literal shortcut fails completes exactly its first
sweep and reads NONE. The empty-pending test is reached only after a SOME
parent read in the source, so it cannot bypass this root sweep. -/
theorem deletionAscentRun_root_not_shortcut {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head head initial) (root : initial.headers head = none)
    (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (run : DeletionAscentRun I query head head initial result iterations pops) :
    ∃ swept n, DeletionSweepRun I query head head initial swept n ∧ swept.queue = [] ∧ result = ⟨none, swept⟩ := by
  cases run with
  | shortcut level state stop => exact False.elim (notStop stop)
  | finish_none failed sweep empty next => exact ⟨_, _, sweep, empty, rfl⟩
  | finish_empty failed sweep empty next pendingEmpty =>
      have frame := deletionSweepRun_level_frame (ancestor_refl I.jungle head) shape.sweep sweep
      rw [frame, root] at next
      contradiction
  | ascend failed sweep empty next pendingNonempty tail =>
      have frame := deletionSweepRun_level_frame (ancestor_refl I.jungle head) shape.sweep sweep
      rw [frame, root] at next
      contradiction

end LNF.Reducible
