module

public import LNF.Reducible.DeletionRetainedBodies

public section

/-! Whole final-family frames off the original h-enclosing chain and at
vertices outside the old h family. Only original-h links can change; actual
ascent/release introduces no old transitive membership. These structural
frames combine with computed NCA to give complete current-family semantics. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nonhead_frame_off_chain_members (old updated : V → Option V) (head : V)
    (frame : ∀ vertex, old vertex ≠ some head → updated vertex = old vertex)
    (membersOld : ∀ outer vertex, TransitiveMembers updated outer vertex → TransitiveMembers old outer vertex)
    (outer : V) (different : outer ≠ head) (notEnclosed : ¬ TransitiveMembers old outer head) (vertex : V) :
    TransitiveMembers updated outer vertex ↔ TransitiveMembers old outer vertex := by
  constructor
  · exact membersOld outer vertex
  · intro member
    induction member with
    | direct link =>
        have notHead : _ ≠ some head := fun headed => different (Option.some.inj (link.symm.trans headed))
        exact TransitiveMembers.direct ((frame _ notHead).trans link)
    | @inner parent vertex prior last ih =>
        have notParent : parent ≠ head := fun same => notEnclosed (by simpa only [same] using prior)
        have notHead : _ ≠ some head := fun headed => notParent (Option.some.inj (last.symm.trans headed))
        exact TransitiveMembers.inner ih ((frame vertex notHead).trans last)

omit [DecidableEq V] in
theorem nonhead_frame_outside_members (old updated : V → Option V) (head : V)
    (frame : ∀ vertex, old vertex ≠ some head → updated vertex = old vertex)
    (membersOld : ∀ outer vertex, TransitiveMembers updated outer vertex → TransitiveMembers old outer vertex)
    (outer vertex : V) (outside : ¬ TransitiveMembers old head vertex) :
    TransitiveMembers updated outer vertex ↔ TransitiveMembers old outer vertex := by
  constructor
  · exact membersOld outer vertex
  · intro member
    revert outside
    induction member with
    | direct link =>
        intro outside
        have notHead : _ ≠ some head := fun headed => outside (TransitiveMembers.direct headed)
        exact TransitiveMembers.direct ((frame _ notHead).trans link)
    | @inner parent vertex prior last ih =>
        intro outside
        have parentOutside : ¬ TransitiveMembers old head parent := fun inside => outside (TransitiveMembers.inner inside last)
        have notHead : _ ≠ some head := fun headed => outside (TransitiveMembers.direct headed)
        exact TransitiveMembers.inner (ih parentOutside) ((frame vertex notHead).trans last)

theorem nearestCommonHeader_off_chain_not_common (J : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders J headers) (source target head : V)
    (found : nearestCommonHeader J headers strict source target = some head)
    (outer : V) (different : outer ≠ head) (notEnclosed : ¬ TransitiveMembers headers outer head) :
    ¬ (Reach (HeaderEdge headers) outer source ∧ Reach (HeaderEdge headers) outer target) := by
  intro common
  have chain := nearestCommonHeader_nearest J headers strict source target head found common.1 common.2
  exact notEnclosed ((header_members_iff_transitive J headers (fun p v link => strict v p link) outer head).mp ⟨different, chain⟩)

theorem common_header_off_chain_members_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outer : V) (different : outer ≠ head) (notEnclosed : ¬ TransitiveMembers state.headers outer head) (vertex : V) :
    TransitiveMembers state.headers outer vertex ↔ NaturalMembers (withBackEdge I source target false) outer vertex := by
  have current := header_not_common_natural_remove I registered unique success source target outer
    (nearestCommonHeader_off_chain_not_common I.jungle state.headers strict source target head found outer different notEnclosed) vertex
  exact ⟨fun member => current.mpr (collapse_members_return I valid registered unique success member),
    fun natural => natural_members_captured I registered unique success (current.mp natural)⟩

theorem deletionAscentReleaseRun_off_chain_members {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (outer : V) (different : outer ≠ head) (notEnclosed : ¬ TransitiveMembers initial.headers outer head) (vertex : V) :
    TransitiveMembers final.headers outer vertex ↔ TransitiveMembers initial.headers outer vertex :=
  nonhead_frame_off_chain_members initial.headers final.headers head
    (deletionAscentReleaseRun_nonhead_header_frame shape run release)
    (deletionAscentReleaseRun_members_old shape run release) outer different notEnclosed vertex

theorem deletionAscentReleaseRun_outside_members {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (outer vertex : V) (outside : ¬ TransitiveMembers initial.headers head vertex) :
    TransitiveMembers final.headers outer vertex ↔ TransitiveMembers initial.headers outer vertex :=
  nonhead_frame_outside_members initial.headers final.headers head
    (deletionAscentReleaseRun_nonhead_header_frame shape run release)
    (deletionAscentReleaseRun_members_old shape run release) outer vertex outside

theorem executeSourceDeletionNormal_off_chain_families_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (remaining : List V) (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ outer, outer ≠ head → ¬ TransitiveMembers state.headers outer head →
      ∀ vertex, TransitiveMembers final.headers outer vertex ↔ NaturalMembers current outer vertex := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  have shape := initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, nodup, frozen⟩ :=
    executeSourceDeletionNormal_runs current registered head state.headers remaining proper guarded notStop
  intro outer different notEnclosed vertex
  exact (deletionAscentReleaseRun_off_chain_members (I := current) shape run release outer different notEnclosed vertex).trans
    (common_header_off_chain_members_exact I valid registered unique success strict source target head found outer different notEnclosed vertex)

theorem executeSourceDeletionNormal_outside_families_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ vertex, ¬ TransitiveMembers state.headers head vertex →
      ∀ outer, TransitiveMembers final.headers outer vertex ↔ NaturalMembers current outer vertex := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  have shape := initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, iterationsBound, popsBound, nodup, frozen⟩ :=
    executeSourceDeletionNormal_runs current registered head state.headers remaining proper guarded notStop
  intro vertex notMember outer
  have frame := deletionAscentReleaseRun_outside_members (I := current) shape run release outer vertex notMember
  have natural := common_header_outside_natural_iff I valid registered unique success strict source target head found outside notTree outer vertex notMember
  exact frame.trans ((collapse_members_iff_natural I valid registered unique success outer vertex).trans natural.symm)

end LNF.Reducible
