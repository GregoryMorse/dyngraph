module

public import LNF.Reducible.DeletionAllChildren
import LNF.Reducible.DeletionSweepGroups

public section

/-! Real entry closure into the whole old common-h family after the actual
normal program. Whole proper groups are framed by computed NCA; captured
and released original children use their proved final predecessor labels. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem header_original_child_parent (original updated : V → Option V)
    (shrinks : ∀ outer vertex, TransitiveMembers updated outer vertex → TransitiveMembers original outer vertex)
    {head vertex parent : V} (headed : original vertex = some head) (link : updated vertex = some parent) :
    parent = head ∨ TransitiveMembers original parent head := by
  have old := shrinks parent vertex (TransitiveMembers.direct link)
  cases old with
  | direct prior => exact Or.inl (Option.some.inj (prior.symm.trans headed))
  | @inner middle vertex path prior =>
      have same : middle = head := Option.some.inj (prior.symm.trans headed)
      subst middle
      exact Or.inr path

theorem executeSourceDeletionNormal_original_child_parent_chain (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∀ key parent, headers key = some head → final.headers key = some parent →
      parent = head ∨ TransitiveMembers final.headers parent head := by
  dsimp only
  let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
  have shape := initializeDeletionAscent_shape I query head headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, _⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _
    (deletionAscentRun_release_chain shape run)
  have frame : ∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) →
      (executeSourceDeletionNormal I registered head headers remaining proper guarded notStop).headers vertex = headers vertex := by
    intro vertex below
    exact (deletionReleaseRun_outer_header_frame residual enclosing release vertex below).trans
      (deletionAscentRun_outer_header_frame shape run vertex below)
  intro key parent headed link
  rcases header_original_child_parent headers _ (deletionAscentReleaseRun_members_old shape run release) headed link with same | path
  · exact Or.inl same
  · exact Or.inr (transitive_members_rank_prefix_mono I.jungle headers _
      (deletionAscent_initial_strict I.jungle headers proper) (I.jungle.pre (some head))
      (fun vertex below => (frame vertex below).symm) path (Nat.le_refl _))

/-- Every current real edge into ANY old-h member respects ALL of its final
containing families. This derives entry closure for changed original-h
children and unchanged proper groups, without assuming enclosing families
are complete. Targets outside the old-h family remain a separate job. -/
theorem executeSourceDeletionNormal_common_affected_entries (I : CollapseInputs V) (valid : ValidInput I)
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
    ∀ outer predecessor vertex, current.edge predecessor vertex = true → predecessor ≠ outer →
      TransitiveMembers state.headers head vertex → TransitiveMembers final.headers outer vertex →
      TransitiveMembers final.headers outer predecessor := by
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
  have innerFrame : ∀ inner, TransitiveMembers state.headers head inner → ∀ vertex,
      TransitiveMembers final.headers inner vertex ↔ TransitiveMembers state.headers inner vertex := by
    intro inner nested vertex
    have lower := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) nested
    have different : inner ≠ head := by intro same; subst inner; omega
    have notEnclosed : ¬ TransitiveMembers state.headers inner head := by
      intro reverse
      have upper := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) reverse
      omega
    exact deletionAscentReleaseRun_off_chain_members (I := current) shape run release inner different notEnclosed vertex
  have childEntries : ∀ predecessor vertex parent, state.headers vertex = some head →
      current.edge predecessor vertex = true → predecessor ≠ parent → final.headers vertex = some parent →
      TransitiveMembers final.headers parent predecessor := by
    intro predecessor vertex parent oldHeaded edge different link
    by_cases self : predecessor = vertex
    · subst predecessor
      exact TransitiveMembers.direct link
    · by_cases atHead : predecessor = head
      · subst predecessor
        rcases executeSourceDeletionNormal_original_child_parent_chain current registered head state.headers remaining proper guarded notStop
            vertex parent oldHeaded link with same | member
        · exact False.elim (different same.symm)
        · exact member
      · have oldMember := entries head predecessor vertex edge atHead (TransitiveMembers.direct oldHeaded)
        by_cases back : staticBack current predecessor vertex = true
        · have inherited := backs predecessor vertex edge back
          exact transitive_members_compose final.headers (TransitiveMembers.direct link)
            ((innerFrame vertex (TransitiveMembers.direct oldHeaded) predecessor).mpr inherited)
        · have nonback : staticBack current predecessor vertex = false := by
            cases value : staticBack current predecessor vertex with
            | false => rfl
            | true => exact False.elim (back value)
          have keyHeaded : state.headers (query predecessor) = some head :=
            findLoopHead_member_parent I.jungle state.headers strict head oldMember
          have admitted := (deletionSweepPredKeys_mem current query head head state.headers [] vertex (query predecessor)).mpr
            ⟨by simp, Or.inl keyHeaded, predecessor, registered predecessor, edge, self, nonback, rfl⟩
          have keyMember := (closed vertex (allChildren vertex oldHeaded) (query predecessor) admitted).2 parent link
          rcases findLoopHead_owns_source I.jungle state.headers strict predecessor head with same | inherited
          · simpa only [query, same] using keyMember
          · exact transitive_members_compose final.headers keyMember
              ((innerFrame (query predecessor) (TransitiveMembers.direct keyHeaded) predecessor).mpr inherited)
  have directEntries : ∀ predecessor vertex parent, TransitiveMembers state.headers head vertex →
      current.edge predecessor vertex = true → predecessor ≠ parent → final.headers vertex = some parent →
      TransitiveMembers final.headers parent predecessor := by
    intro predecessor vertex parent affected edge different link
    by_cases oldHeaded : state.headers vertex = some head
    · exact childEntries predecessor vertex parent oldHeaded edge different link
    · have frame := deletionAscentReleaseRun_nonhead_header_frame (I := current) shape run release vertex oldHeaded
      have oldLink : state.headers vertex = some parent := frame.symm.trans link
      have nested : TransitiveMembers state.headers head parent := by
        cases affected with
        | direct prior => exact False.elim (oldHeaded prior)
        | @inner middle vertex prior last =>
            have same : middle = parent := Option.some.inj (last.symm.trans oldLink)
            subst middle
            exact prior
      exact (innerFrame parent nested predecessor).mpr
        (entries parent predecessor vertex edge different (TransitiveMembers.direct oldLink))
  intro outer predecessor vertex edge different affected member
  cases member with
  | direct link => exact directEntries predecessor _ outer affected edge different link
  | @inner parent vertex prior last =>
      by_cases atParent : predecessor = parent
      · subst predecessor
        exact prior
      · exact transitive_members_compose final.headers prior
          (directEntries predecessor vertex parent affected edge atParent last)

end LNF.Reducible
