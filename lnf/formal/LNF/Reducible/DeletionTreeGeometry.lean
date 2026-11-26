module

public import LNF.Reducible.DeletionRepairedForward

public section

/-! D2 geometry at a deleted old tree edge and the literal source back-cross
interval test. For a real edge in a valid input it equals CROSS classification;
for an absent repaired-tree edge that equality must not be assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- The old tree source is outside any moved region lying below its target. -/
theorem deletion_tree_source_outside_moved (old : Jungle V) (source target : V)
    (tree : old.realTreeEdge source target) (moved : V → Prop)
    (subtree : ∀ v, moved v → old.Anc target v) : ¬ moved source := by
  intro included
  have same : source = target := ancestor_antisymm (reach_edge tree) (subtree source included)
  rw [← same] at tree
  exact real_tree_irreflexive old source tree

omit [DecidableEq V] in
/-- D2 fixes the old source's whole root path, so the repaired target cannot
become its ancestor even when edges inside the moved subtree reverse. -/
theorem deletion_tree_target_not_above_source (old current : Jungle V) (source target : V)
    (tree : old.realTreeEdge source target) (moved : V → Prop)
    (region : SubtreeRegion old current moved)
    (subtree : ∀ v, moved v → old.Anc target v)
    (parents : ∀ v, ¬ moved v → old.parent v = current.parent v) : ¬ current.Anc target source := by
  intro below
  have outside := deletion_tree_source_outside_moved old source target tree moved subtree
  have oldBelow := (outside_moved_ancestry_iff old current moved region parents target source outside).mpr below
  have same : source = target := ancestor_antisymm (reach_edge tree) oldBelow
  rw [← same] at tree
  exact real_tree_irreflexive old source tree

omit [DecidableEq V] in
/-- Literal dfs.do_isBackCrossEdge guard, including at an absent deleted edge. -/
@[expose] def sourceDeletionBackCross (J : Jungle V) (source target : V) : Bool :=
  decide (J.post (some target) < J.pre (some source))

omit [DecidableEq V] in
/-- A true literal back-cross guard rules out both ancestry directions. -/
theorem sourceDeletionBackCross_geometry (J : Jungle V) (source target : V)
    (gap : sourceDeletionBackCross J source target = true) :
    source ≠ target ∧ ¬ J.Anc source target ∧ ¬ J.Anc target source := by
  have earlier : J.post (some target) < J.pre (some source) := of_decide_eq_true gap
  have different : source ≠ target := by
    intro same
    subst target
    have interval := J.interval_valid (some source)
    omega
  refine ⟨different, ?_, ?_⟩
  · intro ancestor
    have bound := (ancestor_iff_interval J source target).mp ancestor
    have interval := J.interval_valid (some target)
    omega
  · intro ancestor
    have bound := (ancestor_iff_interval J target source).mp ancestor
    have interval := J.interval_valid (some source)
    omega

omit [DecidableEq V] in
/-- In the already verified repaired-forward case the literal source test
is false, supplying its concrete scalar binding independently of edge presence. -/
theorem sourceDeletionBackCross_forward_false (J : Jungle V) (source target : V)
    (forward : J.Anc source target) : sourceDeletionBackCross J source target = false := by
  have bound := (ancestor_iff_interval J source target).mp forward
  have interval := J.interval_valid (some target)
  have absent : ¬ J.post (some target) < J.pre (some source) := by omega
  simp [sourceDeletionBackCross, absent]

/-- On a present real edge of a valid DFS input, CROSS classification is
exactly the source interval-gap test. The absent repaired edge is excluded
from this theorem's premise, as required by the concrete source routine. -/
theorem sourceDeletionBackCross_on_real_edge (I : CollapseInputs V) (valid : ValidInput I)
    (source target : V) (edge : I.edge source target = true) :
    sourceDeletionBackCross I.jungle source target = sourceDeletionCross I.jungle source target := by
  by_cases gap : I.jungle.post (some target) < I.jungle.pre (some source)
  · have geometry := sourceDeletionBackCross_geometry I.jungle source target (by simp [sourceDeletionBackCross, gap])
    have notTree : ¬ I.jungle.realTreeEdge source target := fun tree => geometry.2.1 (reach_edge tree)
    have classified := (classifier_guards I.jungle source target .cross).mpr
      ⟨geometry.1, notTree, geometry.2.2, geometry.2.1⟩
    simp [sourceDeletionBackCross, sourceDeletionCross, gap, classified]
  · have notCross : classify I.jungle source target ≠ .cross := by
      intro classified
      have geometry := (classifier_guards I.jungle source target .cross).mp classified
      have dfs := (configurationOfInput I valid).dfs_valid (some source) (some target)
        (Or.inl ⟨source, target, rfl, rfl, edge⟩)
      rcases dfs with forward | backward | separated
      · exact geometry.2.2.2 (real_tree_project forward)
      · exact geometry.2.2.1 (real_tree_project backward)
      · exact gap separated
    simp [sourceDeletionBackCross, sourceDeletionCross, gap, notCross]


/-- The already verified repaired-forward caller's classifier bit equals
the literal Python interval test, even though the removed edge is absent. -/
theorem deletion_tree_forward_backcross_binding (old current : CollapseInputs V) (valid : ValidInput current)
    (source target : V) (tree : old.jungle.realTreeEdge source target)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b) :
    sourceDeletionBackCross current.jungle source target = sourceDeletionCross current.jungle source target := by
  rw [sourceDeletionBackCross_forward_false current.jungle source target forward]
  exact (deletion_tree_forward_flags old current valid source target tree forward single).2.2.symm

end LNF.Reducible
