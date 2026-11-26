module

public import LNF.Reducible.CaptureFamilies

public section

/-! Old-loop convexity along new DFS paths when the real graph only loses edges.
This supplies the retained-group nesting premise for deletion reattachment,
without assuming any correct repaired parent map or current loop family. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- A surviving clear target reaches the starting header along the actual committed chain. -/
theorem clearRun_target_reach {new : Jungle V} {headers : V → Option V} {affected : List V} {origin : V}
    {current result : Option V} {skipped : List V} (run : ClearRun new headers affected origin current result skipped)
    (head : V) (target : result = some head) :
    ∃ first, current = some first ∧ Reach (HeaderEdge headers) head first := by
  induction run with
  | empty => contradiction
  | @keep first _ =>
    have same := Option.some.inj target
    subst head
    exact ⟨first, rfl, Reach.refl⟩
  | @drop first _ _ _ _ ih =>
    obtain ⟨parent, link, history⟩ := ih target
    exact ⟨first, rfl, Reach.tail history link⟩

/-- Committed and lift targets in the actual clearing retain an old transitive family link. -/
theorem clearing_effective_old_member (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) (v head : V)
    (target : effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads v = some head) :
    TransitiveMembers headers head v := by
  change effectiveHeaders headers (clearPass old new headers strict affected
    (clearingVertices vertices moved affected) emptyOverlay).heads v = some head at target
  rw [clearPass_effective] at target
  by_cases selected : v ∈ clearingVertices vertices moved affected
  · rw [if_pos selected] at target
    obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected v (headers v)
    obtain ⟨first, link, history⟩ := clearRun_target_reach run head target
    have order := header_reach_pre old headers (fun p v edge => strict v p edge) history
    have lower := strict v first link
    have different : head ≠ v := by intro same; subst head; omega
    exact (header_members_iff_transitive old headers (fun p v edge => strict v p edge) head v).mp
      ⟨different, Reach.tail history link⟩
  · rw [if_neg selected] at target
    exact TransitiveMembers.direct target

omit [DecidableEq V] in
/-- New subtree walks in an edge-deleted graph propagate old domination and remain inside the old header's subtree. -/
theorem subgraph_inner_walk_old_domination (old current : CollapseInputs V) (oldValid : ValidInput old)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true) (outer inner : V)
    (nested : current.jungle.Anc outer inner) (different : outer ≠ inner) {a b : V}
    (walk : Reach (inside (fun x y => current.edge x y = true) (current.jungle.Anc inner)) a b)
    (dominated : Dominates (collapseGraph old) none (some outer) (some b)) :
    Dominates (collapseGraph old) none (some outer) (some a) ∧
      Reach (inside (fun x y => old.edge x y = true) (old.jungle.Anc outer)) a b := by
  revert dominated
  induction walk with
  | refl => exact fun dominated => ⟨dominated, Reach.refl⟩
  | @tail middle target _ step ih =>
    intro dominated
    have outsideRoot : target ≠ outer := by
      have lower := proper_ancestor_pre_lt nested different
      have weak := ((ancestor_iff_interval current.jungle inner target).mp step.2.1).1
      intro same
      subst target
      omega
    have oldEdge := edges middle target step.2.2
    have middleDominated := dominated_real_predecessor old outer target middle outsideRoot dominated oldEdge
    obtain ⟨sourceDominated, oldWalk⟩ := ih middleDominated
    exact ⟨sourceDominated, Reach.tail oldWalk
      ⟨augmented_dominator_ancestor old oldValid outer middle middleDominated,
       augmented_dominator_ancestor old oldValid outer target dominated, oldEdge⟩⟩

/-- An old loop containing a descendant on a new tree path also contains every intermediate header below it. -/
theorem maintained_family_new_tree_convex (old current : CollapseInputs V)
    (oldValid : ValidInput old) (currentValid : ValidInput current)
    (registered : ∀ v, v ∈ old.vertices) (unique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (outer inner v : V) (nested : current.jungle.Anc outer inner) (different : outer ≠ inner)
    (below : current.jungle.Anc inner v) (member : TransitiveMembers state.headers outer v) :
    TransitiveMembers state.headers outer inner := by
  have oldDomination := (forest_exact_dominance_nested old registered unique state forest).dominance outer v member
  have tree := tree_path_inside (configurationOfInput current currentValid) (ancestor_refl current.jungle inner) below
  obtain ⟨innerDominated, oldTree⟩ := subgraph_inner_walk_old_domination old current oldValid edges outer inner nested different tree oldDomination
  have evidence := forest
  obtain ⟨oracle, executed, headers, _⟩ := evidence
  have oracleMember : TransitiveMembers oracle.headers outer v := by rw [← headers]; exact member
  have oldReturn := collapse_members_return old oldValid registered unique executed oracleMember
  have natural : NaturalMembers old outer inner :=
    ⟨Ne.symm different, augmented_dominator_ancestor old oldValid outer inner innerDominated, reach_trans oldTree oldReturn.2.2⟩
  rw [headers]
  exact natural_members_captured old registered unique executed natural

/-- A late deletion capture cannot steal an old outer member without its header already belonging to that old outer loop. -/
theorem deletion_capture_old_member_nested (old current : CollapseInputs V)
    (oldValid : ValidInput old) (currentValid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (edges : ∀ a b, current.edge a b = true → old.edge a b = true)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective current.jungle headers overlay)
    (outer inner : V) (nested : current.jungle.Anc outer inner) (different : outer ≠ inner)
    {body : List V} (collected : collectValidate (repairCollection current headers overlay proper inner) = some body)
    (key : V) (included : key ∈ body) (oldMember : TransitiveMembers state.headers outer key) :
    TransitiveMembers state.headers outer inner := by
  have allowed := collected_body_allowed _ registered collected included
  have below : current.jungle.Anc inner key := (ancestor_iff_interval current.jungle inner key).mpr (of_decide_eq_true allowed)
  exact maintained_family_new_tree_convex old current oldValid currentValid oldRegistered oldUnique state forest edges outer inner key
    nested different below oldMember

end LNF.Reducible
