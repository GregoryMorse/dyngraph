module

public import LNF.Reducible.DeletionAscentCoverage

public section

/-! Global current-family SOUNDNESS of actual fixed-jungle normal deletion,
including non-root ascent and final release. Every stale original-h child
is accounted for by actual traces. Missing-family completeness and nearest
parents, successful-first-shortcut and repaired-tree cases remain required. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- All direct links and ALL transitive final families have actual current
returns. Original stale children are captured or released by the executable,
not assumed absent. This has NO root condition. -/
theorem executeSourceDeletionNormal_common_sound (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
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
      (∀ key, state.headers key = some head → ¬ NaturalMembers current head key → key ∈ ascent.state.body ++ trace) ∧
      (∀ vertex parent, final.headers vertex = some parent → NaturalMembers current parent vertex) ∧
      (∀ outer vertex, TransitiveMembers final.headers outer vertex → NaturalMembers current outer vertex) := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep current query head head state.headers [] remaining
  let ascent := executeSourceDeletionAscent current registered head state.headers remaining proper guarded
  let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, returned⟩ :=
    executeSourceDeletionNormal_original_groups_return I valid registered unique success strict source target head found notTree remaining guarded notStop
  have different : ascent.destination ≠ some head := fun same =>
    notStop ((deletionAscentRun_same_head_iff (I := current) shape run).mp same)
  let first := executeDeletionSweep current registered query head head (ancestor_refl I.jungle head) initial shape.sweep
  obtain ⟨firstPops, firstRun, firstEmpty⟩ :=
    executeDeletionSweep_run current registered query head head (ancestor_refl I.jungle head) initial shape.sweep
  have coverage : ∀ key, state.headers key = some head → ¬ NaturalMembers current head key → key ∈ ascent.state.body ++ trace := by
    intro key headed lost
    have stale := (common_header_first_release_closure_exact I valid registered unique success strict source target head found outside notTree
      (by simpa only [initial, pending] using firstRun) firstEmpty key).mpr ⟨headed, lost⟩
    exact deletionAscentReleaseRun_prior_closure_covered (I := current) shape rfl firstRun run different release empty key stale
  have linksNatural : ∀ vertex parent, final.headers vertex = some parent → NaturalMembers current parent vertex := by
    intro vertex parent link
    by_cases oldHeaded : state.headers vertex = some head
    · by_cases visited : vertex ∈ ascent.state.body ++ trace
      · exact returned vertex visited oldHeaded parent link vertex (Or.inl rfl)
      · have frame := deletionAscentReleaseRun_unvisited_header_frame (I := current) run release vertex visited
        have same : parent = head := Option.some.inj (link.symm.trans (frame.trans oldHeaded))
        subst parent
        by_cases natural : NaturalMembers current head vertex
        · exact natural
        · exact False.elim (visited (coverage vertex oldHeaded natural))
    · have frame := deletionAscentReleaseRun_nonhead_header_frame (I := current) shape run release vertex oldHeaded
      have oldLink : state.headers vertex = some parent := frame.symm.trans link
      have notHead : parent ≠ head := fun same => oldHeaded (by simpa only [same] using oldLink)
      exact common_header_nonhead_link_natural I valid registered unique success strict source target head found outside notTree oldLink notHead
  refine ⟨iterations, pops, trace, run, release, empty, bound, coverage, linksNatural, ?_⟩
  intro outer vertex member
  induction member with
  | direct link => exact linksNatural _ _ link
  | @inner between vertex prior last ih => exact natural_members_nested current ih (linksNatural vertex between last)

/-- The actual accepted-edge selector derives computed NCA, singleton pending
and every old guard. ALL final families are current-natural at non-root heads
too. Missing current members and nearest parents are not claimed here. -/
theorem executeSelectedDeletionNormal_all_members_natural (I : CollapseInputs V) (valid : ValidInput I)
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
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ outer vertex, TransitiveMembers final.headers outer vertex → NaturalMembers current outer vertex := by
  have heads := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := by
    rw [selected] at heads
    exact heads.symm
  have proper := (collapse_stage_invariant I registered unique success).links
  have pending := chooseDeletionHeader_pending_eq_source_rep I.jungle state.headers strict
    (fun key parent link => (proper key parent link).1) source target backCross outside head remaining selected
  have guarded := chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
    edge crossGeometry outside head remaining selected
  obtain ⟨iterations, pops, trace, run, release, empty, bound, coverage, links, families⟩ :=
    executeSourceDeletionNormal_common_sound I valid registered unique success strict source target head found outside notTree remaining pending guarded notStop
  exact families

end LNF.Reducible
