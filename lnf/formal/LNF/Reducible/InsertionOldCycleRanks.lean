module

public import LNF.Reducible.InsertionRepeatedWalkBoundary
import LNF.Reducible.DeletionRankPaths
import LNF.Reducible.ClearFamilies

public section

/-!
DFS cycle ranks for the remaining walk queries. An ordinary return region
containing no proper tree ancestor of its endpoint has no earlier-rank return
vertex. This localizes cycles without HU. In the moved/current subtree, D2
excludes old ancestors of a fixed outside source-chain header. Old target
ancestry then turns every current moved back source into an OLD natural member.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- The least-rank vertex of an ordinary return is a tree ancestor of
its endpoint. If the region excludes every proper such ancestor, the
endpoint's rank bounds the starting vertex. No HU or finite-map oracle. -/
theorem cycle_region_return_pre_bound (C : Configuration V) (region : V → Prop) (head : V)
    (noEarlierAncestor : ∀ v, region v → C.jungle.Anc v head → v = head)
    {key : V} (included : region key) (returned : Reach (inside C.edge region) key head) :
    C.jungle.pre (some head) ≤ C.jungle.pre (some key) := by
  obtain ⟨minimum, retained, startBound, _, _, after⟩ :=
    reach_pre_minimum_split C.jungle C.edge region included returned
  have white : Reach (inside C.edge (fun v => C.jungle.pre (some minimum) ≤ C.jungle.pre (some v))) minimum head :=
    reach_mono (fun _ _ link => ⟨link.1.2, link.2.1.2, link.2.2⟩) after
  have above := jungle_white_path C white
  have same := noEarlierAncestor minimum retained above
  rw [same] at startBound
  exact startBound

omit [DecidableEq V] in
/-- Every vertex of a cycle through this region stays in the endpoint's
real tree subtree. Return-path minimum ranks derive each next white-path
bound; no monotone ordinary-edge order or current domination is assumed. -/
theorem cycle_region_tree_path_localizes (C : Configuration V) (region : V → Prop) (head : V)
    (noEarlierAncestor : ∀ v, region v → C.jungle.Anc v head → v = head)
    {key : V} (walk : Reach (inside C.edge region) head key)
    (returned : Reach (inside C.edge region) key head) :
    C.jungle.Anc head key ∧ Reach (inside C.edge (C.jungle.Anc head)) head key := by
  revert returned
  induction walk with
  | refl => exact fun _ => ⟨ancestor_refl C.jungle head, Reach.refl⟩
  | @tail previous finish history step ih =>
    intro back
    have previousBack := reach_trans (reach_edge step) back
    have before := ih previousBack
    have bound := cycle_region_return_pre_bound C region head noEarlierAncestor step.2.1 back
    have below := white_path_step C before.1 step.2.2 bound
    exact ⟨below, Reach.tail before.2 ⟨before.1, below, step.2.2⟩⟩

/-- If a source-chain header was an OLD target ancestor, EVERY current
back source in M is an OLD natural member at it. The current target-to-raw
tree walk uses only OLD ordinary edges: its sources are in M, unlike the
inserted source. D2 excludes OLD moved ancestors of this outside header.
The old tree head-to-target walk plus that ordinary moved walk and raw back
edge form an OLD cycle in the allowed region; minimum ranks localize it.
There is no HU, old/current forest map or output/body certificate premise. -/
theorem insertion_moved_back_old_natural_of_old_target_ancestor (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (head : V) (headSource : current.jungle.Anc head source) (oldTarget : old.jungle.Anc head target)
    (raw : V) (movedRaw : raw ∈ moved) (edge : current.edge raw head = true)
    (back : staticBack current raw head = true) :
    NaturalMembers old head raw := by
  let movedRegion : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let region : V → Prop := fun v => old.jungle.Anc head v ∨ v ∈ moved
  have sourceOutside := insertion_bounded_query_outside_moved current.jungle moved source target source adopted subtree (Nat.le_refl _)
  have headOutside := insertion_bounded_query_outside_moved current.jungle moved source target head adopted subtree
    ((ancestor_iff_interval current.jungle head source).mp headSource).1
  have targetMoved := (subtree target).mpr (ancestor_refl current.jungle target)
  have noEarlierAncestor : ∀ v, region v → old.jungle.Anc v head → v = head := by
    intro v included above
    rcases included with below | movedV
    · exact (ancestor_antisymm below above).symm
    · have currentAbove := (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) movedRegion parents
        v head headOutside).mp above
      have currentBelow := ancestor_trans (Reach.tail headSource adopted) ((subtree v).mp movedV)
      have same : head = v := ancestor_antisymm currentBelow currentAbove
      exact False.elim (headOutside (same.symm ▸ movedV))
  have originalTree := tree_path_inside (configurationOfInput old oldValid) (ancestor_refl old.jungle head) oldTarget
  have before : Reach (inside (fun a b => old.edge a b = true) region) head target :=
    reach_mono (fun _ _ step => ⟨Or.inl step.1, Or.inl step.2.1, step.2.2⟩) originalTree
  have currentTree := tree_path_inside (configurationOfInput current valid) (ancestor_refl current.jungle target) ((subtree raw).mp movedRaw)
  have movedWalk : Reach (inside (fun a b => old.edge a b = true) region) target raw := by
    apply reach_mono _ currentTree
    intro a b step
    have movedA := (subtree a).mpr step.1
    have movedB := (subtree b).mpr step.2.1
    have notUpdated : ¬ (a = source ∧ b = target) := by
      rintro ⟨same, _⟩
      subst a
      exact sourceOutside movedA
    have oldEdge : old.edge a b = true := by
      have ordinary := step.2.2
      change current.edge a b = true at ordinary
      rw [single a b, if_neg notUpdated] at ordinary
      exact ordinary
    exact ⟨Or.inr movedA, Or.inr movedB, oldEdge⟩
  have notUpdated : ¬ (raw = source ∧ head = target) := by
    rintro ⟨_, same⟩
    have movedHead : head ∈ moved := by rw [same]; exact targetMoved
    exact headOutside movedHead
  have oldEdge : old.edge raw head = true := by
    rw [single raw head, if_neg notUpdated] at edge
    exact edge
  have returned : Reach (inside (fun a b => old.edge a b = true) region) raw head :=
    reach_edge ⟨Or.inr movedRaw, Or.inl (ancestor_refl old.jungle head), oldEdge⟩
  have localized := cycle_region_tree_path_localizes (configurationOfInput old oldValid) region head noEarlierAncestor
    (reach_trans before movedWalk) returned
  exact ⟨(staticBack_iff current raw head).mp back |>.1, localized.1,
    reach_edge ⟨localized.1, ancestor_refl old.jungle head, oldEdge⟩⟩

/-- An unaffected OLD target ancestor on the current source chain already
has EVERY current back source in the ACTUAL computed clearing. Outside raw
vertices use D2; moved raw vertices use the preceding old-cycle theorem.
Old R1 captures those OLD natural members and exact clearing retains them.
No current HU, accepted repair or desired entry/back/output map is assumed.
Non-recomputation walk headers derive the unaffected condition from K. -/
theorem insertion_clearing_old_target_ancestor_back_members (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (head : V) (headSource : current.jungle.Anc head source) (oldTarget : old.jungle.Anc head target)
    (untouched :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      head ∉ affected) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    ∀ raw, current.edge raw head = true → staticBack current raw head = true →
      TransitiveMembers (effectiveHeaders state.headers initial.heads) head raw := by
  dsimp only at untouched ⊢
  let movedRegion : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  have headOutside := insertion_bounded_query_outside_moved current.jungle moved source target head adopted subtree
    ((ancestor_iff_interval current.jungle head source).mp headSource).1
  have targetMoved := (subtree target).mpr (ancestor_refl current.jungle target)
  have evidence := forest
  obtain ⟨oracle, oldRun, oldHeaders, _⟩ := evidence
  intro raw edge back
  have oldNatural : NaturalMembers old head raw := by
    by_cases movedRaw : raw ∈ moved
    · exact insertion_moved_back_old_natural_of_old_target_ancestor old current oldValid valid moved source target adopted
        subtree parents single head headSource oldTarget raw movedRaw edge back
    · have guard := (staticBack_iff current raw head).mp back
      have oldBelow := (outside_moved_ancestry_iff old.jungle current.jungle (fun v => v ∈ moved) movedRegion parents
        head raw movedRaw).mpr guard.2
      have notUpdated : ¬ (raw = source ∧ head = target) := by
        rintro ⟨_, same⟩
        have movedHead : head ∈ moved := by rw [same]; exact targetMoved
        exact headOutside movedHead
      have oldEdge : old.edge raw head = true := by
        rw [single raw head, if_neg notUpdated] at edge
        exact edge
      exact ⟨guard.1, oldBelow, reach_edge ⟨oldBelow, ancestor_refl old.jungle head, oldEdge⟩⟩
  have oldMember : TransitiveMembers state.headers head raw := by
    rw [oldHeaders]
    exact natural_members_captured old oldRegistered oldUnique oldRun oldNatural
  exact (maintained_clearing_members_exact old oldRegistered oldUnique state forest current.jungle moved movedRegion parents
    head raw).mpr ⟨untouched, oldMember⟩

end LNF.Reducible
