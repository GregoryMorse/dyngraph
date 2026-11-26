module

public import LNF.Reducible.InsertionRetainedConvexity

public section

/-!
Old ordinary-edge returns for later-ranked insertion prefix families.
The inserted pair cannot occur in a source-excluding current subtree.
Old domination then propagates on that actual ordinary-edge walk.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every real step inside a current subtree excluding the updated source
is an old ordinary edge. The actual inside walk, with its current subtree
vertices, is retained; no unchanged DFS topology is assumed. -/
theorem source_excluded_inside_walk_old_edges (old current : CollapseInputs V) (source target head : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (safe : ¬ current.jungle.Anc head source) {a b : V}
    (walk : Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc head)) a b) :
    Reach (inside (fun x y => old.edge x y = true) (current.jungle.Anc head)) a b := by
  apply reach_mono _ walk
  intro x y step
  have notUpdated : ¬ (x = source ∧ y = target) := fun same => safe (same.1 ▸ step.1)
  have edge := step.2.2
  change current.edge x y = true at edge
  rw [single x y, if_neg notUpdated] at edge
  exact ⟨step.1, step.2.1, edge⟩

omit [DecidableEq V] in
/-- Old domination propagates backwards along old ordinary edges whose
current subtree ranks exclude the old family header. The resulting walk
is inside the OLD header subtree, by old valid-input domination ancestry. -/
theorem ranked_old_edges_walk_domination (old : CollapseInputs V) (oldValid : ValidInput old)
    (currentJungle : Jungle V) (outer head : V)
    (before : currentJungle.pre (some outer) < currentJungle.pre (some head)) {a b : V}
    (walk : Reach (inside (fun x y => old.edge x y = true) (currentJungle.Anc head)) a b)
    (dominated : Dominates (collapseGraph old) none (some outer) (some b)) :
    Dominates (collapseGraph old) none (some outer) (some a) ∧
      Reach (inside (fun x y => old.edge x y = true) (old.jungle.Anc outer)) a b := by
  revert dominated
  induction walk with
  | refl => exact fun dominated => ⟨dominated, Reach.refl⟩
  | @tail middle finish _ step ih =>
    intro dominated
    have different : finish ≠ outer := by
      have after := ((ancestor_iff_interval currentJungle head finish).mp step.2.1).1
      intro same
      subst finish
      omega
    have middleDominated := dominated_real_predecessor old outer finish middle different dominated step.2.2
    obtain ⟨startDominated, history⟩ := ih middleDominated
    exact ⟨startDominated, Reach.tail history
      ⟨augmented_dominator_ancestor old oldValid outer middle middleDominated,
       augmented_dominator_ancestor old oldValid outer finish dominated, step.2.2⟩⟩

/-- A later-than-source current return into an OLD family member adds only
OLD members to that earlier enclosing family. Domination and every return
are derived from old R1 and the real inside walk. Current HU and a correctly
reconstructed current forest are not premises. -/
theorem old_family_source_excluding_member (old current : CollapseInputs V) (oldValid : ValidInput old)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (source target : V)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (outer head v : V) (later : current.jungle.pre (some source) < current.jungle.pre (some head))
    (before : current.jungle.pre (some outer) < current.jungle.pre (some head))
    (parent : TransitiveMembers state.headers outer head) (natural : NaturalMembers current head v) :
    TransitiveMembers state.headers outer v := by
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleParent : TransitiveMembers oracle.headers outer head := by rw [← headers]; exact parent
  have oldNatural := collapse_members_return old oldValid registered unique executed oracleParent
  have dominated := collapse_header_dominance old registered unique executed oracleParent
  have walk := source_excluded_inside_walk_old_edges old current source target head single
    (insertion_capture_safe_of_pre current.jungle source head later) natural.2.2
  obtain ⟨startDominated, oldWalk⟩ := ranked_old_edges_walk_domination old oldValid current.jungle outer head before walk dominated
  have different : v ≠ outer := by
    have after := ((ancestor_iff_interval current.jungle head v).mp natural.2.1).1
    intro same
    subst v
    omega
  have returned : NaturalMembers old outer v :=
    ⟨different, augmented_dominator_ancestor old oldValid outer v startDominated, reach_trans oldWalk oldNatural.2.2⟩
  rw [headers]
  exact natural_members_captured old registered unique executed returned

end LNF.Reducible
