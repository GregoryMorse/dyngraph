module

public import LNF.Reducible.DeletionAscentPassage
import LNF.Reducible.DeletionSweepGroups

public section

/-! Surviving real back edges are saturated by the actual normal deletion
forest, including strict enclosing headers. The proof uses actual passage
and seed scans plus the derived complete original-child trace. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionAscentReleaseRun_enclosing_back_key {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (registered : ∀ v, v ∈ I.vertices)
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (emptyBody : initial.body = [])
    (seeded : initial.queue = deletionSweepSeeds I query head head initial.headers initial.body)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body
      (deletionReleaseStateOfSweep ascent.state) final trace)
    (allChildren : ∀ key, initial.headers key = some head → key ∈ ascent.state.body ++ trace)
    {outer raw key : V} (above : TransitiveMembers initial.headers outer head)
    (headed : initial.headers key = some head) (edge : I.edge raw outer = true)
    (back : staticBack I raw outer = true) (lifted : query raw = key) :
    TransitiveMembers final.headers outer key := by
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _
    (deletionAscentRun_release_chain shape run)
  have finalPrefix : ∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) →
      final.headers vertex = initial.headers vertex := by
    intro vertex below
    exact (deletionReleaseRun_outer_header_frame residual enclosing release vertex below).trans
      (deletionAscentRun_outer_header_frame shape run vertex below)
  have passage := deletionAscentRun_enclosing_passage initial.headers shape run seeded
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ visited => False.elim (List.not_mem_nil (emptyBody ▸ visited))) (Or.inr above)
  rcases passage with ⟨destination, nonempty, contains⟩ | witness
  · have bound : I.jungle.pre (some destination) ≤ I.jungle.pre (some head) := by
      rcases enclosing with absent | ⟨parent, present, ancestor⟩
      · rw [nonempty] at absent
        cases absent
      · have same : parent = destination := Option.some.inj (present.symm.trans nonempty)
        subst parent
        exact (ancestor_iff_interval I.jungle destination head).mp ancestor |>.1
    have destinationMember : TransitiveMembers final.headers destination key := by
      rcases List.mem_append.mp (allChildren key headed) with captured | popped
      · exact deletionAscentReleaseRun_destination_body_members shape run emptyBody release nonempty key captured
      · exact TransitiveMembers.direct ((deletionReleaseRun_released_header release key popped).trans nonempty)
    rcases contains with same | member
    · subst outer
      exact destinationMember
    · have finalContains := transitive_members_rank_prefix_mono I.jungle ascent.state.headers final.headers
        (deletionReleaseShape_strict residual) (I.jungle.pre (some head))
        (fun vertex below => (deletionReleaseRun_outer_header_frame residual enclosing release vertex below).symm) member bound
      exact transitive_members_compose final.headers finalContains destinationMember
  · obtain ⟨start, swept, n, startShape, seeds, reads, sweep, empty, rankFrame, chain, included, retained⟩ := witness
    have captured : key ∈ swept.body := by
      by_cases previous : key ∈ start.body
      · exact deletionSweepRun_initial_body sweep key previous
      · have startHeaded : start.headers key = some head := (reads key previous).trans headed
        have queued : key ∈ start.queue := by
          rw [seeds]
          exact (deletionSweepSeeds_mem I query head outer start.headers start.body key).mpr
            ⟨previous, Or.inl startHeaded, raw, registered raw, edge, (staticBack_iff I raw outer).mp back |>.1, back, lifted⟩
        have closure : DeletionSweepClosure I query head outer start key := PredClosure.seed queued
        exact deletionSweepRun_closure_complete startShape.sweep.fresh sweep empty closure
    have sweptShape := deletionSweepRun_shape (deletionAscentShape_enclosing startShape) startShape.sweep sweep
    obtain ⟨parent, link, bound, _⟩ := chain key captured
    have finalRead : final.headers key = swept.headers key :=
      (deletionReleaseRun_body_header_frame residual enclosing release key (included key captured)).trans (retained key captured)
    exact header_members_retained_parent_prefix I.jungle swept.headers final.headers
      (deletionSweepShape_strict sweptShape) head key parent link bound
      (fun vertex below => (finalPrefix vertex below).trans (rankFrame vertex below).symm) finalRead
      (deletionBodyParentChain_member (deletionSweepShape_strict sweptShape) chain captured)

/-- ALL surviving current real back sources belong to their target's final
family, also when that target strictly encloses old common h. No correct
final natural family or completed visited set is supplied as a premise. -/
theorem executeSourceDeletionNormal_common_back_saturated (I : CollapseInputs V) (valid : ValidInput I)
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
    SaturatedBackMembers current final.headers := by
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
  intro predecessor outer edge back
  by_cases enclosingOld : TransitiveMembers state.headers outer head
  · by_cases affected : TransitiveMembers state.headers head predecessor
    · have keyHeaded : state.headers (query predecessor) = some head :=
        findLoopHead_member_parent I.jungle state.headers strict head affected
      have keyMember := deletionAscentReleaseRun_enclosing_back_key (I := current) registered shape run rfl rfl release allChildren
        enclosingOld keyHeaded edge back (rfl : query predecessor = query predecessor)
      rcases findLoopHead_owns_source I.jungle state.headers strict predecessor head with same | inherited
      · simpa only [query, same] using keyMember
      · have lower := strict (query predecessor) head keyHeaded
        have different : query predecessor ≠ head := by intro same; rw [same] at lower; omega
        have notEnclosed : ¬ TransitiveMembers state.headers (query predecessor) head := by
          intro reverse
          have upper := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) reverse
          omega
        have unchanged := deletionAscentReleaseRun_off_chain_members (I := current) shape run release
          (query predecessor) different notEnclosed predecessor
        exact transitive_members_compose final.headers keyMember (unchanged.mpr inherited)
    · exact (deletionAscentReleaseRun_outside_members (I := current) shape run release outer predecessor affected).mpr
        (backs predecessor outer edge back)
  · have classification := (staticBack_iff current predecessor outer).mp back
    have natural : NaturalMembers current outer predecessor :=
      ⟨classification.1, classification.2, reach_edge ⟨classification.2, ancestor_refl I.jungle outer, edge⟩⟩
    by_cases same : outer = head
    · subst outer
      exact (executeSourceDeletionNormal_common_family_exact I valid registered unique success strict source target head found outside notTree
        remaining pending guarded notStop predecessor).mpr natural
    · exact (executeSourceDeletionNormal_off_chain_families_exact I valid registered unique success strict source target head found
        remaining guarded notStop outer same enclosingOld predecessor).mpr natural

end LNF.Reducible
