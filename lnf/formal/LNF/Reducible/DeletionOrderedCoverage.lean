module

public import LNF.Reducible.DeletionCommonCompleteness

public section

/-! Ordered capture closure for the actual enclosing ascent. Completed
sweeps collect original-h predecessors at their target's level or below;
shared-body exclusion and rank-prefix frames preserve these assignments.
No semantic natural-family completeness is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem header_reach_rank_prefix_mono (J : Jungle V) (before after : V → Option V)
    (strict : StrictHeaders J before) (bound : Nat)
    (frame : ∀ v, J.pre (some v) ≤ bound → after v = before v)
    {outer vertex : V} (chain : Reach (HeaderEdge before) outer vertex)
    (below : J.pre (some vertex) ≤ bound) : Reach (HeaderEdge after) outer vertex := by
  induction chain with
  | refl => exact Reach.refl
  | @tail parent vertex history link ih =>
      have prior : J.pre (some parent) ≤ bound := Nat.le_trans (Nat.le_of_lt (strict vertex parent link)) below
      exact Reach.tail (ih prior) ((frame vertex below).trans link)

omit [DecidableEq V] in
theorem header_members_retained_parent_prefix (J : Jungle V) (before after : V → Option V)
    (strict : StrictHeaders J before) (head vertex parent : V)
    (link : before vertex = some parent)
    (bounded : J.pre (some parent) ≤ J.pre (some head))
    (frame : ∀ key, J.pre (some key) ≤ J.pre (some head) → after key = before key)
    (retained : after vertex = before vertex)
    {outer : V} (member : TransitiveMembers before outer vertex) :
    TransitiveMembers after outer vertex := by
  cases member with
  | direct headed => exact TransitiveMembers.direct (retained.trans headed)
  | @inner middle vertex prior headed =>
      have same : middle = parent := Option.some.inj (headed.symm.trans link)
      subst middle
      exact TransitiveMembers.inner
        (transitive_members_rank_prefix_mono J before after strict (J.pre (some head))
          (fun key below => (frame key below).symm) prior bounded) (retained.trans link)

/-- Every shared-body parent lies in the protected rank prefix, and its
header path reaches the current level. -/
@[expose] def DeletionBodyParentChain (J : Jungle V) (head level : V) (state : DeletionSweepState V) : Prop :=
  ∀ vertex, vertex ∈ state.body → ∃ parent, state.headers vertex = some parent ∧
    J.pre (some parent) ≤ J.pre (some head) ∧ Reach (HeaderEdge state.headers) level parent

omit [DecidableEq V] in
theorem deletionBodyParentChain_member {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (strict : StrictHeaders J state.headers) (chain : DeletionBodyParentChain J head level state)
    {vertex : V} (visited : vertex ∈ state.body) : TransitiveMembers state.headers level vertex := by
  obtain ⟨parent, link, _, path⟩ := chain vertex visited
  have before := header_reach_pre J state.headers (fun p v edge => strict v p edge) path
  have after := strict vertex parent link
  have different : level ≠ vertex := by intro same; subst vertex; omega
  exact (header_members_iff_transitive J state.headers (fun p v edge => strict v p edge) level vertex).mp
    ⟨different, Reach.tail path link⟩

/-- Frozen original-h predecessor closure includes the actual retained
parent of each captured target, not merely membership in a global body. -/
def DeletionRankedPredClosed (I : CollapseInputs V) (query : V → V) (head : V)
    (original : V → Option V) (state : DeletionSweepState V) : Prop :=
  ∀ target, target ∈ state.body → ∃ parent, state.headers target = some parent ∧
    I.jungle.pre (some parent) ≤ I.jungle.pre (some head) ∧
    ∀ candidate, candidate ∈ deletionSweepPredKeys I query head head original [] target →
      candidate ∈ state.body ∧ TransitiveMembers state.headers parent candidate

theorem deletionSweepRun_body_parent_chain {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionSweepRun I query head level initial final n)
    (chain : DeletionBodyParentChain I.jungle head level initial) :
    DeletionBodyParentChain I.jungle head level final := by
  have enclosing := deletionAscentShape_enclosing shape
  have levelBound : I.jungle.pre (some level) ≤ I.jungle.pre (some head) := by
    rcases shape.chain with same | member
    · subst level; exact Nat.le_refl _
    · exact Nat.le_of_lt (transitive_members_strict I.jungle initial.headers
        (fun p v edge => deletionSweepShape_strict shape.sweep v p edge) member)
  intro vertex visited
  by_cases old : vertex ∈ initial.body
  · obtain ⟨parent, link, bounded, path⟩ := chain vertex old
    refine ⟨parent, (deletionSweepRun_initial_header_frame enclosing shape.sweep run vertex old).trans link, bounded, ?_⟩
    exact header_reach_rank_prefix_mono I.jungle initial.headers final.headers
      (deletionSweepShape_strict shape.sweep) _
      (deletionSweepRun_outer_header_frame enclosing shape.sweep run) path bounded
  · exact ⟨level, deletionSweepRun_new_body_headed run vertex visited old, levelBound, Reach.refl⟩

theorem deletionBodyParentChain_reseed {I : CollapseInputs V} {query : V → V} {head level parent : V}
    {state : DeletionSweepState V}
    (chain : DeletionBodyParentChain I.jungle head level state)
    (link : state.headers level = some parent) :
    DeletionBodyParentChain I.jungle head parent (deletionAscentReseed I query head parent state) := by
  intro vertex visited
  obtain ⟨owner, headed, bounded, path⟩ := chain vertex visited
  exact ⟨owner, headed, bounded, reach_trans (reach_edge link) path⟩

theorem deletionSweepRun_ranked_pred_closed {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (original : V → Option V)
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionSweepRun I query head level initial final n) (empty : final.queue = [])
    (frame : ∀ vertex, vertex ∉ initial.body → initial.headers vertex = original vertex)
    (chain : DeletionBodyParentChain I.jungle head level initial)
    (closed : DeletionRankedPredClosed I query head original initial) :
    DeletionRankedPredClosed I query head original final := by
  have enclosing := deletionAscentShape_enclosing shape
  have finalChain := deletionSweepRun_body_parent_chain shape run chain
  have finalShape := deletionSweepRun_shape enclosing shape.sweep run
  intro target visited
  by_cases old : target ∈ initial.body
  · obtain ⟨parent, link, bounded, predecessors⟩ := closed target old
    refine ⟨parent, (deletionSweepRun_initial_header_frame enclosing shape.sweep run target old).trans link, bounded, ?_⟩
    intro candidate admitted
    obtain ⟨prior, member⟩ := predecessors candidate admitted
    obtain ⟨owner, headed, rank, _⟩ := chain candidate prior
    exact ⟨deletionSweepRun_initial_body run candidate prior,
      header_members_retained_parent_prefix I.jungle initial.headers final.headers
        (deletionSweepShape_strict shape.sweep) head candidate owner headed rank
        (deletionSweepRun_outer_header_frame enclosing shape.sweep run)
        (deletionSweepRun_initial_header_frame enclosing shape.sweep run candidate prior) member⟩
  · obtain ⟨_, headed, bounded, path⟩ := finalChain target visited
    have assigned := deletionSweepRun_new_body_headed run target visited old
    have rank : I.jungle.pre (some level) ≤ I.jungle.pre (some head) := by
      rw [assigned] at headed
      cases Option.some.inj headed
      exact bounded
    refine ⟨level, assigned, rank, ?_⟩
    intro candidate admitted
    have captured : candidate ∈ final.body := by
      by_cases previous : candidate ∈ initial.body
      · exact deletionSweepRun_initial_body run candidate previous
      · obtain ⟨_, allowed, raw, registered, edge, different, nonback, lifted⟩ :=
          (deletionSweepPredKeys_mem I query head head original [] target candidate).mp admitted
        have originalHead : original candidate = some head := allowed.elim id id
        have currentHead : initial.headers candidate = some head := (frame candidate previous).trans originalHead
        have expansion : DeletionSweepExpansion I query head level initial candidate target :=
          (deletionSweepPredKeys_mem I query head level initial.headers initial.body target candidate).mpr
            ⟨previous, Or.inl currentHead, raw, registered, edge, different, nonback, lifted⟩
        rcases (deletionSweepRun_closure_invariant run).capturedClosed target visited old candidate expansion with queued | captured
        · rw [empty] at queued
          exact False.elim (List.not_mem_nil queued)
        · exact captured
    exact ⟨captured, deletionBodyParentChain_member (deletionSweepShape_strict finalShape) finalChain captured⟩

theorem deletionAscentRun_ranked_pred_closed {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (original : V → Option V) (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    (frame : ∀ vertex, vertex ∉ initial.body → initial.headers vertex = original vertex)
    (chain : DeletionBodyParentChain I.jungle head level initial)
    (closed : DeletionRankedPredClosed I query head original initial) :
    DeletionRankedPredClosed I query head original ascent.state := by
  revert shape frame chain closed
  induction run with
  | shortcut level state stop => intro shape frame chain closed; exact closed
  | finish_none notStop sweep empty next =>
      intro shape frame chain closed
      exact deletionSweepRun_ranked_pred_closed original shape sweep empty frame chain closed
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape frame chain closed
      exact deletionSweepRun_ranked_pred_closed original shape sweep empty frame chain closed
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape frame chain closed
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have nextShape := deletionAscentShape_parent (query := query) sweptShape next
      have nextFrame : ∀ vertex, vertex ∉ (deletionAscentReseed I query head parent swept).body →
          (deletionAscentReseed I query head parent swept).headers vertex = original vertex := by
        intro vertex outside
        have prior : vertex ∉ initial.body := fun visited => outside (deletionSweepRun_initial_body sweep vertex visited)
        exact (deletionSweepRun_header_frame sweep vertex outside).trans (frame vertex prior)
      have sweptClosed := deletionSweepRun_ranked_pred_closed original shape sweep empty frame chain closed
      exact ih nextShape nextFrame
        (deletionBodyParentChain_reseed (deletionSweepRun_body_parent_chain shape sweep chain) next)
        (by simpa only [DeletionRankedPredClosed, deletionAscentReseed, initializeDeletionSweep] using sweptClosed)

theorem deletionAscentRun_empty_body_ranked_pred_closed {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (empty : initial.body = []) :
    DeletionRankedPredClosed I query head initial.headers ascent.state := by
  exact deletionAscentRun_ranked_pred_closed initial.headers shape run (fun _ _ => rfl)
    (fun _ visited => False.elim (List.not_mem_nil (empty ▸ visited)))
    (fun _ visited => False.elim (List.not_mem_nil (empty ▸ visited)))

theorem deletionAscentReleaseRun_ranked_pred_closed {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (empty : initial.body = [])
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body
      (deletionReleaseStateOfSweep ascent.state) final trace) :
    ∀ target, target ∈ ascent.state.body → ∃ parent, final.headers target = some parent ∧
      I.jungle.pre (some parent) ≤ I.jungle.pre (some head) ∧
      ∀ candidate, candidate ∈ deletionSweepPredKeys I query head head initial.headers [] target →
        candidate ∈ ascent.state.body ∧ TransitiveMembers final.headers parent candidate := by
  have closed := deletionAscentRun_empty_body_ranked_pred_closed shape run empty
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _
    (deletionAscentRun_release_chain shape run)
  intro target visited
  obtain ⟨parent, link, bounded, predecessors⟩ := closed target visited
  refine ⟨parent, (deletionReleaseRun_body_header_frame residual enclosing release target visited).trans link, bounded, ?_⟩
  intro candidate admitted
  obtain ⟨captured, member⟩ := predecessors candidate admitted
  obtain ⟨owner, headed, rank, _⟩ := closed candidate captured
  exact ⟨captured, header_members_retained_parent_prefix I.jungle ascent.state.headers final.headers
    (deletionReleaseShape_strict residual) head candidate owner headed rank
    (deletionReleaseRun_outer_header_frame residual enclosing release)
    (deletionReleaseRun_body_header_frame residual enclosing release candidate captured) member⟩


omit [DecidableEq V] in
/-- A target's family membership lifts through its immediate parent's
family, including a direct child at the outer header itself. -/
theorem transitive_members_lift_parent_group (headers : V → Option V) {outer parent target candidate : V}
    (link : headers target = some parent) (member : TransitiveMembers headers outer target)
    (group : TransitiveMembers headers parent candidate) : TransitiveMembers headers outer candidate := by
  cases member with
  | direct headed =>
      have same : outer = parent := Option.some.inj (headed.symm.trans link)
      subst outer
      exact group
  | @inner middle target prior headed =>
      have same : middle = parent := Option.some.inj (headed.symm.trans link)
      subst middle
      exact transitive_members_compose headers prior group

/-- All original-h predecessor paths starting in an actual captured
family remain in that same family, with every traversed key visited. -/
theorem deletionRankedPredClosed_paths {I : CollapseInputs V} {query : V → V} {head : V}
    {original headers : V → Option V} {body : List V}
    (closed : ∀ target, target ∈ body → ∃ parent, headers target = some parent ∧
      I.jungle.pre (some parent) ≤ I.jungle.pre (some head) ∧
      ∀ candidate, candidate ∈ deletionSweepPredKeys I query head head original [] target →
        candidate ∈ body ∧ TransitiveMembers headers parent candidate)
    {outer target candidate : V} (visited : target ∈ body) (member : TransitiveMembers headers outer target)
    (path : PredClosure (fun candidate target => candidate ∈ deletionSweepPredKeys I query head head original [] target)
      (fun key => key = target) candidate) :
    candidate ∈ body ∧ TransitiveMembers headers outer candidate := by
  induction path with
  | @seed key seed => subst key; exact ⟨visited, member⟩
  | @pred candidate target edge previous ih =>
      obtain ⟨parent, link, _, predecessors⟩ := closed target ih.1
      obtain ⟨captured, sameFamily⟩ := predecessors candidate edge
      exact ⟨captured, transitive_members_lift_parent_group headers link ih.2 sameFamily⟩

theorem executeSourceDeletionNormal_ranked_pred_closed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∀ target, target ∈ ascent.state.body → ∃ parent, final.headers target = some parent ∧
      I.jungle.pre (some parent) ≤ I.jungle.pre (some head) ∧
      ∀ candidate, candidate ∈ deletionSweepPredKeys I query head head headers [] target →
        candidate ∈ ascent.state.body ∧ TransitiveMembers final.headers parent candidate := by
  dsimp only
  obtain ⟨iterations, pops, trace, run, release, _⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  exact deletionAscentReleaseRun_ranked_pred_closed
    (initializeDeletionAscent_shape I _ head headers remaining proper guarded) run rfl release

theorem executeSourceDeletionNormal_pred_paths (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∀ outer target candidate, target ∈ ascent.state.body → TransitiveMembers final.headers outer target →
      PredClosure (fun candidate target => candidate ∈ deletionSweepPredKeys I query head head headers [] target)
        (fun key => key = target) candidate →
      candidate ∈ ascent.state.body ∧ TransitiveMembers final.headers outer candidate := by
  dsimp only
  intro outer target candidate visited member path
  exact deletionRankedPredClosed_paths
    (executeSourceDeletionNormal_ranked_pred_closed I registered head headers remaining proper guarded notStop) visited member path


/-- All earlier body assignments lie below a nonempty stopping destination.
The destination is read from the actual shortcut/parent-read branch. -/
theorem deletionAscentRun_destination_body_chain {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    (chain : DeletionBodyParentChain I.jungle head level initial)
    {destination : V} (nonempty : ascent.destination = some destination) :
    DeletionBodyParentChain I.jungle head destination ascent.state := by
  revert shape chain nonempty
  induction run with
  | shortcut level state stop =>
      intro shape chain nonempty
      cases Option.some.inj nonempty
      exact chain
  | finish_none notStop sweep empty next =>
      intro shape chain nonempty
      cases nonempty
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      intro shape chain nonempty
      cases Option.some.inj nonempty
      have sweptChain := deletionSweepRun_body_parent_chain shape sweep chain
      intro vertex visited
      obtain ⟨owner, link, bounded, path⟩ := sweptChain vertex visited
      exact ⟨owner, link, bounded, reach_trans (reach_edge next) path⟩
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape chain nonempty
      have sweptChain := deletionSweepRun_body_parent_chain shape sweep chain
      exact ih (deletionAscentShape_parent (query := query) (deletionAscentShape_after_sweep shape sweep) next)
        (deletionBodyParentChain_reseed sweptChain next) nonempty

theorem deletionAscentReleaseRun_destination_body_members {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (empty : initial.body = [])
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body
      (deletionReleaseStateOfSweep ascent.state) final trace)
    {destination : V} (nonempty : ascent.destination = some destination) :
    ∀ vertex, vertex ∈ ascent.state.body → TransitiveMembers final.headers destination vertex := by
  have chain := deletionAscentRun_destination_body_chain shape run
    (fun _ visited => False.elim (List.not_mem_nil (empty ▸ visited))) nonempty
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _
    (deletionAscentRun_release_chain shape run)
  intro vertex visited
  obtain ⟨parent, link, bounded, _⟩ := chain vertex visited
  exact header_members_retained_parent_prefix I.jungle ascent.state.headers final.headers
    (deletionReleaseShape_strict residual) head vertex parent link bounded
    (deletionReleaseRun_outer_header_frame residual enclosing release)
    (deletionReleaseRun_body_header_frame residual enclosing release vertex visited)
    (deletionBodyParentChain_member (deletionReleaseShape_strict residual) chain visited)

theorem executeSourceDeletionNormal_destination_body_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (head : V) (headers : V → Option V) (remaining : List V)
    (proper : ∀ key parent, headers key = some parent → I.jungle.Anc parent key ∧ parent ≠ key)
    (guarded : ∀ key, key ∈ remaining → headers key = some head)
    (notStop : let query := fun source => findLoopHead I.jungle headers (deletionAscent_initial_strict I.jungle headers proper) source head
      ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep I query head head headers [] remaining)) :
    let ascent := executeSourceDeletionAscent I registered head headers remaining proper guarded
    let final := executeSourceDeletionNormal I registered head headers remaining proper guarded notStop
    ∀ destination, ascent.destination = some destination →
      ∀ vertex, vertex ∈ ascent.state.body → TransitiveMembers final.headers destination vertex := by
  dsimp only
  intro destination nonempty
  obtain ⟨iterations, pops, trace, run, release, _⟩ :=
    executeSourceDeletionNormal_runs I registered head headers remaining proper guarded notStop
  exact deletionAscentReleaseRun_destination_body_members
    (initializeDeletionAscent_shape I _ head headers remaining proper guarded) run rfl release nonempty

end LNF.Reducible
