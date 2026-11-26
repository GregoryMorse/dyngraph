module

public import LNF.Reducible.DeletionTreeHead
import LNF.Reducible.Parent

public section

/-! Geometry needed to exclude an unheaded own-source pending key after
valid single-tree-edge deletion. This uses old subtree membership and real
edge/dominance boundaries, without assuming a correct repaired family. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- D2 and the old deleted-target subtree keep every current source
descendant in the old source subtree, including internally reversed nodes. -/
theorem deletion_tree_source_subtree_old (old current : Jungle V) (source target : V)
    (tree : old.realTreeEdge source target) (moved : V → Prop)
    (oldSubtree : ∀ v, moved v → old.Anc target v)
    (parents : ∀ v, ¬ moved v → old.parent v = current.parent v)
    {vertex : V} (below : current.Anc source vertex) : old.Anc source vertex := by
  classical
  induction below with
  | refl => exact ancestor_refl old source
  | @tail middle vertex history edge ih =>
      by_cases inside : moved vertex
      · exact ancestor_trans (reach_edge tree) (oldSubtree vertex inside)
      · have oldEdge : old.realTreeEdge middle vertex := by
          change old.parent vertex = some middle
          rw [parents vertex inside]
          exact edge
        exact Reach.tail ih oldEdge

omit [DecidableEq V] in
/-- Real-edge deletion propagates old dominance backwards along a current
tree path lying strictly above the putative dominating header. -/
theorem subgraph_tree_path_old_domination (old current : CollapseInputs V) (valid : ValidInput current)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (head source target : V) (walk : current.jungle.Anc source target)
    (below : current.jungle.Anc target head) (different : target ≠ head)
    (dominated : Dominates (collapseGraph old) none (some head) (some target)) :
    Dominates (collapseGraph old) none (some head) (some source) := by
  revert below different dominated
  induction walk with
  | refl => intro below different dominated; exact dominated
  | @tail middle target history edge ih =>
      intro below different dominated
      have oldEdge := edges middle target (valid.realTree middle target edge)
      have middleDominated := dominated_real_predecessor old head target middle different dominated oldEdge
      have middleBelow : current.jungle.Anc middle head := ancestor_trans (reach_edge edge) below
      have middleDifferent : middle ≠ head := by
        intro same
        subst middle
        exact different (ancestor_antisymm below (reach_edge edge))
      exact ih middleBelow middleDifferent middleDominated



/-- A current loop strictly below the repaired source cannot contain the
old tree-edge target. Otherwise its least old DFS vertex is that target,
and old R1 makes the target dominate the source, contradicting the old tree. -/
theorem deletion_tree_inner_loop_excluded (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (source target : V) (tree : old.jungle.realTreeEdge source target)
    (moved : V → Prop) (oldSubtree : ∀ v, moved v → old.jungle.Anc target v)
    (parents : ∀ v, ¬ moved v → old.jungle.parent v = current.jungle.parent v)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (inner : V) (belowSource : current.jungle.Anc source inner) (properSource : source ≠ inner)
    (natural : NaturalMembers current inner target) : False := by
  classical
  let region := current.jungle.Anc inner
  let E := fun a b => current.edge a b = true
  let S := fun v => region v ∧ Reach (inside E region) v inner
  have innerIn : S inner := ⟨ancestor_refl current.jungle inner, Reach.refl⟩
  have targetIn : S target := natural.2
  have currentStrong : ∀ a b, S a → S b → Reach (inside E S) a b := by
    intro a b ha hb
    have first := reach_inside_of_returns E region S inner (fun _ member returns => ⟨member, returns⟩)
      ha.2 (Reach.refl : Reach (inside E region) inner inner)
    have treeWalk := tree_path_inside (configurationOfInput current valid)
      (ancestor_refl current.jungle inner) hb.1
    have second := reach_inside_of_returns E region S inner (fun _ member returns => ⟨member, returns⟩)
      treeWalk hb.2
    exact reach_trans first second
  have oldStrong : ∀ a b, S a → S b → Reach (inside (fun a b => old.edge a b = true) S) a b := by
    intro a b ha hb
    exact reach_mono (fun x y link => ⟨link.1, link.2.1, edges x y link.2.2⟩) (currentStrong a b ha hb)
  have oldBelow : ∀ v, S v → old.jungle.Anc source v := by
    intro v member
    exact deletion_tree_source_subtree_old old.jungle current.jungle source target tree moved oldSubtree parents
      (ancestor_trans belowSource member.1)
  have differentSource : ∀ v, S v → v ≠ source := by
    intro v member same
    subst v
    exact properSource (ancestor_antisymm belowSource member.1)
  have pickMinimum : ∀ n, (∃ v, S v ∧ old.jungle.pre (some v) = n) →
      ∃ m, S m ∧ ∀ v, S v → old.jungle.pre (some m) ≤ old.jungle.pre (some v) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨v, member, rank⟩
      by_cases bound : ∀ w, S w → n ≤ old.jungle.pre (some w)
      · refine ⟨v, member, ?_⟩
        intro w included
        rw [rank]
        exact bound w included
      · have smaller : ∃ w, S w ∧ old.jungle.pre (some w) < n := by
          apply Classical.byContradiction
          intro impossible
          apply bound
          intro w included
          have notLess : ¬ old.jungle.pre (some w) < n := fun less => impossible ⟨w, included, less⟩
          omega
        obtain ⟨w, included, less⟩ := smaller
        exact ih (old.jungle.pre (some w)) less ⟨w, included, rfl⟩
  obtain ⟨minimum, minimumIn, minimal⟩ := pickMinimum (old.jungle.pre (some target)) ⟨target, targetIn, rfl⟩
  have minimumBelow := minimum_discovery_region (configurationOfInput old oldValid) minimumIn minimal oldStrong
  have minimumIsTarget : minimum = target := by
    have path := minimumBelow target targetIn
    cases path with
    | refl => rfl
    | @tail previous target history edge =>
        have sameParent : previous = source := Option.some.inj (edge.symm.trans tree)
        have toSource : old.jungle.Anc minimum source := by
          rw [← sameParent]
          exact history
        exact False.elim (differentSource minimum minimumIn (ancestor_antisymm toSource (oldBelow minimum minimumIn)))
  have oldTargetBelow : ∀ v, S v → old.jungle.Anc target v := by
    intro v included
    rw [← minimumIsTarget]
    exact minimumBelow v included
  have oldNatural : NaturalMembers old target inner := by
    refine ⟨Ne.symm natural.1, oldTargetBelow inner innerIn, ?_⟩
    exact reach_mono (fun x y link =>
      ⟨oldTargetBelow x link.1, oldTargetBelow y link.2.1, link.2.2⟩)
      (oldStrong inner target innerIn targetIn)
  obtain ⟨oracle, run, _, _⟩ := forest
  have oldMember := natural_members_captured old oldRegistered oldUnique run oldNatural
  have oldDominance := collapse_header_dominance old oldRegistered oldUnique run oldMember
  have sourceDominance := subgraph_tree_path_old_domination old current valid edges target source inner
    belowSource natural.2.1 (Ne.symm natural.1) oldDominance
  have targetAboveSource := augmented_dominator_ancestor old oldValid target source sourceDominance
  have same : source = target := ancestor_antisymm (reach_edge tree) targetAboveSource
  rw [← same] at tree
  exact real_tree_irreflexive old.jungle source tree


/-- In any accepted current forest, an old tree-edge target in the source
family has the source as its immediate header. Strict intervening current
loops are excluded by old R1 and D2, rather than by a repair-family premise. -/
theorem deletion_tree_target_immediate (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (unique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (source target : V) (tree : old.jungle.realTreeEdge source target)
    (moved : V → Prop) (oldSubtree : ∀ v, moved v → old.jungle.Anc target v)
    (parents : ∀ v, ¬ moved v → old.jungle.parent v = current.jungle.parent v)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    {oracle : CollapseState V} (run : collapse current = some oracle)
    (member : TransitiveMembers oracle.headers source target) : oracle.headers target = some source := by
  obtain ⟨parent, link⟩ := transitive_members_has_parent oracle.headers member
  rcases transitive_members_parent_cases oracle.headers link member with same | inner
  · rw [← same] at link
    exact link
  · have parentNatural := collapse_members_return current valid registered unique run inner
    have targetNatural := collapse_members_return current valid registered unique run (TransitiveMembers.direct link)
    exact False.elim (deletion_tree_inner_loop_excluded old current oldValid valid oldRegistered oldUnique state forest
      source target tree moved oldSubtree parents edges parent parentNatural.2.1 (Ne.symm parentNatural.1) targetNatural)

end LNF.Reducible
