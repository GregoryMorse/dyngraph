module

public import LNF.Reducible.DeletionBoundaryQueries
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.DeletionSweepGroups

public section

/-! Full family entry closure and current natural-family equality of the
computed-common-header normal non-tree deletion, after its first shortcut
fails. Includes all strict enclosing headers and all boundary targets. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem executeSourceDeletionNormal_common_entries (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    FamilyEntries current final.headers := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep current query head head state.headers [] remaining
  let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    executeSourceDeletionNormal_common_all_children I valid registered unique success strict source target head found outside notTree
      remaining pending guarded notStop
  obtain ⟨entries, backs⟩ := fixedDeletion_entries_back I valid registered unique success source target
  have finalBacks := executeSourceDeletionNormal_common_back_saturated I valid registered unique success strict source target head found
    outside notTree remaining pending guarded notStop
  intro outer predecessor vertex edge notHead targetMember
  by_cases affectedTarget : TransitiveMembers state.headers head vertex
  · exact executeSourceDeletionNormal_common_affected_entries I valid registered unique success strict source target head found outside notTree
      remaining pending guarded notStop outer predecessor vertex edge notHead affectedTarget targetMember
  · have oldTarget := (deletionAscentReleaseRun_outside_members (I := current) shape run release outer vertex affectedTarget).mp targetMember
    by_cases affectedSource : TransitiveMembers state.headers head predecessor
    · by_cases back : staticBack current predecessor vertex = true
      · exact transitive_members_compose final.headers targetMember (finalBacks predecessor vertex edge back)
      · have nonback : staticBack current predecessor vertex = false := by
          cases value : staticBack current predecessor vertex with
          | false => rfl
          | true => exact False.elim (back value)
        have parentExists : ∃ level, state.headers vertex = some level := by
          cases oldTarget with
          | direct link => exact ⟨outer, link⟩
          | @inner middle vertex prior link => exact ⟨middle, link⟩
        obtain ⟨level, oldLink⟩ := parentExists
        have above := deletion_boundary_parent_encloses current state.headers strict entries affectedSource affectedTarget edge oldLink
        have levelRank := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) above
        have differentLevel : level ≠ head := by intro same; rw [same] at levelRank; omega
        have notOriginalHead : state.headers vertex ≠ some head := fun link =>
          differentLevel (Option.some.inj (oldLink.symm.trans link))
        have finalLink : final.headers vertex = some level :=
          (deletionAscentReleaseRun_nonhead_header_frame (I := current) shape run release vertex notOriginalHead).trans oldLink
        have natural : NaturalMembers current level vertex := families level vertex
          ((deletionAscentReleaseRun_outside_members (I := current) shape run release level vertex affectedTarget).mpr (TransitiveMembers.direct oldLink))
        have physical : current.jungle.Anc head predecessor :=
          transitive_members_ancestor_of_links current.jungle state.headers (fun v p link => (proper v p link).1) affectedSource
        have differentSource : predecessor ≠ vertex := by intro same; subst predecessor; exact affectedTarget affectedSource
        have placement := deletion_nonback_target_placement current
          (withEdge_remove_non_tree_valid I valid source target notTree) physical edge differentSource nonback
        have queryHeaded : state.headers (query predecessor) = some head :=
          findLoopHead_member_parent I.jungle state.headers strict head affectedSource
        have admitted : query predecessor ∈ deletionSweepPredKeys current query head head state.headers [] vertex :=
          (deletionSweepPredKeys_mem current query head head state.headers [] vertex (query predecessor)).mpr
            ⟨by simp, Or.inl queryHeaded, predecessor, registered predecessor, edge, differentSource, nonback, rfl⟩
        have keyMember := executeSourceDeletionNormal_enclosing_pred_members I valid registered unique success strict source target head found
          outside notTree remaining pending guarded notStop above oldLink placement natural admitted
        have sourceMember : TransitiveMembers final.headers level predecessor := by
          rcases findLoopHead_owns_source I.jungle state.headers strict predecessor head with same | inherited
          · simpa only [query, same] using keyMember
          · have lower := strict (query predecessor) head queryHeaded
            have different : query predecessor ≠ head := by intro same; rw [same] at lower; omega
            have notEnclosing : ¬ TransitiveMembers state.headers (query predecessor) head := by
              intro reverse
              have upper := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) reverse
              omega
            have unchanged := deletionAscentReleaseRun_off_chain_members (I := current) shape run release
              (query predecessor) different notEnclosing predecessor
            exact transitive_members_compose final.headers keyMember (unchanged.mpr inherited)
        rcases header_member_parent_of_link final.headers targetMember finalLink with same | member
        · subst outer
          exact sourceMember
        · exact transitive_members_compose final.headers member sourceMember
    · exact (deletionAscentReleaseRun_outside_members (I := current) shape run release outer predecessor affectedSource).mpr
        (entries outer predecessor vertex edge notHead oldTarget)

/-- ALL final loop families coincide with current natural returns at every
header, including non-root common heads and their strict enclosing loops.
This is the actual source branch, without a supplied complete body/family. -/
theorem executeSourceDeletionNormal_common_all_families_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ outer vertex, TransitiveMembers final.headers outer vertex ↔ NaturalMembers current outer vertex := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
  have entries := executeSourceDeletionNormal_common_entries I valid registered unique success strict source target head found outside notTree
    remaining pending guarded notStop
  have backs := executeSourceDeletionNormal_common_back_saturated I valid registered unique success strict source target head found outside notTree
    remaining pending guarded notStop
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    executeSourceDeletionNormal_common_all_children I valid registered unique success strict source target head found outside notTree
      remaining pending guarded notStop
  intro outer vertex
  exact ⟨families outer vertex, entries_natural_members_lower current final.headers entries backs⟩

/-- Exact immediate-parent equality with any successful current static
collapse follows from all natural families and both strict forests. -/
theorem executeSourceDeletionNormal_common_headers_eq (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining))
    {currentState : CollapseState V} (currentSuccess : collapse (withBackEdge I source target false) = some currentState) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    final.headers = currentState.headers := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
  have currentValid := withEdge_remove_non_tree_valid I valid source target notTree
  have finalStrict := executeSourceDeletionNormal_strict current registered head state.headers remaining proper guarded notStop
  have currentStrict := collapse_header_strict current registered unique currentSuccess
  have families := executeSourceDeletionNormal_common_all_families_exact I valid registered unique success strict source target head found
    outside notTree remaining pending guarded notStop
  funext vertex
  apply header_value_ext_of_members I.jungle final.headers currentState.headers finalStrict (fun v p link => currentStrict p v link) vertex
  intro outer
  exact (families outer vertex).trans (collapse_members_iff_natural current currentValid registered unique currentSuccess outer vertex).symm

end LNF.Reducible
