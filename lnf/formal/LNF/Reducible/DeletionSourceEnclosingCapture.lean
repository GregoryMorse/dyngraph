module

public import LNF.Reducible.DeletionStagePassage

public section

/-! Apply the enclosing-stage collector to the actual computed-common-header
normal source deletion. Its original-h predecessor scan puts every admitted
candidate in the enclosing family, whether ascent reaches that sweep or
stops below it. No complete visited set or final family is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem executeSourceDeletionNormal_enclosing_pred_members (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining))
    {level key candidate : V} (above : TransitiveMembers state.headers level head)
    (headed : state.headers key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    (natural : NaturalMembers (withBackEdge I source target false) level key)
    (admitted : candidate ∈ deletionSweepPredKeys (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] key) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    TransitiveMembers final.headers level candidate := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep current query head head state.headers [] remaining
  let ascent := executeSourceDeletionAscent current registered head state.headers remaining proper guarded
  let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, allChildren, closed, families⟩ :=
    executeSourceDeletionNormal_common_all_children I valid registered unique success strict source target head found outside notTree
      remaining pending guarded notStop
  obtain ⟨entries, backs⟩ := fixedDeletion_entries_back I valid registered unique success source target
  have rank := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) above
  have different : level ≠ head := by intro same; rw [same] at rank; omega
  have passage := deletionAscentRun_enclosing_natural_passage current
    (withEdge_remove_non_tree_valid I valid source target notTree) registered head level key initial strict
    (fun v p link => (proper v p link).1) entries backs shape rfl rfl run above different headed placement natural
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _
    (deletionAscentRun_release_chain shape run)
  rcases passage with ⟨destination, nonempty, contains⟩ | ⟨captured, assigned⟩
  · have originalHead : state.headers candidate = some head :=
      ((deletionSweepPredKeys_mem current query head head state.headers [] key candidate).mp admitted).2.1.elim id id
    have bound : I.jungle.pre (some destination) ≤ I.jungle.pre (some head) := by
      rcases enclosing with absent | ⟨parent, present, ancestor⟩
      · rw [nonempty] at absent
        cases absent
      · have same : parent = destination := Option.some.inj (present.symm.trans nonempty)
        subst parent
        exact (ancestor_iff_interval I.jungle destination head).mp ancestor |>.1
    have destinationMember : TransitiveMembers final.headers destination candidate := by
      rcases List.mem_append.mp (allChildren candidate originalHead) with visited | popped
      · exact deletionAscentReleaseRun_destination_body_members shape run rfl release nonempty candidate visited
      · exact TransitiveMembers.direct ((deletionReleaseRun_released_header release candidate popped).trans nonempty)
    rcases contains with same | member
    · subst level
      exact destinationMember
    · have finalContains := transitive_members_rank_prefix_mono I.jungle ascent.state.headers final.headers
        (deletionReleaseShape_strict residual) (I.jungle.pre (some head))
        (fun vertex below => (deletionReleaseRun_outer_header_frame residual enclosing release vertex below).symm) member bound
      exact transitive_members_compose final.headers finalContains destinationMember
  · have finalHeaded : final.headers key = some level :=
      (deletionReleaseRun_body_header_frame residual enclosing release key captured).trans assigned
    exact (closed key (List.mem_append.mpr (Or.inl captured)) candidate admitted).2 level finalHeaded

end LNF.Reducible
