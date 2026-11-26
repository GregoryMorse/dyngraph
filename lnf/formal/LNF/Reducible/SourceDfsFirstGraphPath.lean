module

public import LNF.Reducible.SourceDfsTreeHeapWalk

public section

/-! The active tree-search stack path preceding the first graph-search frame.
    Each step records the actual false parent-walk guard and the selected
    child's parent read. The path excludes completed sibling frames; these can
    only add earlier visited nodes. Extracting this path from the literal
    mutable stack and proving the later target frame remain separate tasks. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

open ReducibleFlow.Formal
universe u
variable {N : Type u}

inductive FirstGraphPathRun (parent : N → Option N) (target : N) :
    N → N → List N → Prop where
  | graph (node : N) (guard : TreeAncestorRun parent target (some node) true) :
      FirstGraphPathRun parent target node node []
  | tree {node child finish : N} {earlier : List N}
      (guard : TreeAncestorRun parent target (some node) false)
      (childRead : parent child = some node)
      (rest : FirstGraphPathRun parent target child finish earlier) :
      FirstGraphPathRun parent target node finish (node :: earlier)

theorem firstGraphPath_target (parent : N → Option N) (x y start finish : N)
    (earlier : List N) (targetParent : parent y = some x)
    (initialGuard : TreeAncestorRun parent y (some start) false)
    (run : FirstGraphPathRun parent y start finish earlier) :
    finish = y ∧ x ∈ earlier := by
  induction run with
  | graph node guard =>
    have walk := (treeAncestorRun_value parent y node true guard).mp rfl
    exact False.elim (treeAncestorRun_false parent y node initialGuard walk)
  | @tree node child finish earlier guard childRead rest ih =>
    by_cases isTarget : child = y
    · subst child
      have atTarget : finish = y ∧ earlier = [] := by
        cases rest with
        | graph node guard => exact ⟨rfl, rfl⟩
        | tree guard read rest =>
          exact False.elim (treeAncestorRun_false parent y y guard .refl)
      have isSource : node = x := Option.some.inj (childRead.symm.trans targetParent)
      exact ⟨atTarget.1, by simp [isSource]⟩
    · have childGuard : TreeAncestorRun parent y (some child) false :=
        TreeAncestorRun.miss isTarget (by simpa only [childRead] using guard)
      have after := ih childGuard
      exact ⟨after.1, by simp [after.2]⟩

variable {V : Type u}

theorem attached_firstGraph_target [DecidableEq V] (J : Jungle V) (x y : V)
    (forwardCross : J.post (some x) < J.pre (some y)) (path : List (Option V))
    (root finish : Option V) (earlier : List (Option V))
    (lcaSeek : TreeLcaSeekRun (jungleSourceParent J) none path (some x) root)
    (run : FirstGraphPathRun (attachedSourceParent J x y) (some y) root finish earlier) :
    finish = some y ∧ some x ∈ earlier := by
  apply firstGraphPath_target (attachedSourceParent J x y) (some x) (some y) root finish earlier
  · simp [attachedSourceParent, attachedParent]
  · exact attached_lca_initial_guard_false J x y forwardCross path root lcaSeek
  · exact run

end LNF.Reducible.DfsD3
