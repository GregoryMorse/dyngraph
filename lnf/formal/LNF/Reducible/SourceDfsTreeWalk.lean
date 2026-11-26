module

public import LNF.Reducible.SourceDfsD3Guards
import LNF.JungleFacts

public section

/-! The actual graph.Tree helper walks FROM its first argument toward the
    virtual root, searching for its second argument. In particular the call
    isAncestor(u, y) in the insertion hybrid is true for descendants of y,
    not for ancestors of y. These normal source read runs do not assume an
    answer or a correct LCA. The initial attached parent map is computed from
    the literal non-virtual add_edge assignment, not an after-state certificate.
    Source/AST binding: DFS_ADOPTION_SOURCE_BINDING.json. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

open ReducibleFlow.Formal
universe u
variable {N : Type u}

/-- `None` here is Python's terminal None value; a virtual-root node is
    an ordinary element of N, and must not be confused with this sentinel. -/
inductive TreeAncestorRun (parent : N → Option N) (target : N) :
    Option N → Bool → Prop where
  | nil : TreeAncestorRun parent target none false
  | hit : TreeAncestorRun parent target (some target) true
  | miss {node : N} {answer : Bool} (different : node ≠ target)
      (rest : TreeAncestorRun parent target (parent node) answer) :
      TreeAncestorRun parent target (some node) answer

@[expose] def treeParentEdge (parent : N → Option N) (source target : N) : Prop :=
  parent target = some source

theorem treeAncestorRun_true (parent : N → Option N) (target : N)
    (node : Option N) (run : TreeAncestorRun parent target node true) :
    ∃ current, node = some current ∧ Reach (treeParentEdge parent) target current := by
  have general : ∀ node answer, TreeAncestorRun parent target node answer → answer = true →
      ∃ current, node = some current ∧ Reach (treeParentEdge parent) target current := by
    intro node answer execution
    induction execution with
    | nil => intro impossible; cases impossible
    | hit => intro _; exact ⟨target, rfl, .refl⟩
    | @miss current answer different rest ih =>
      intro returned
      obtain ⟨previous, atPrevious, walk⟩ := ih returned
      exact ⟨current, rfl, .tail walk atPrevious⟩
  exact general node true run rfl

theorem treeAncestorRun_false (parent : N → Option N) (target current : N)
    (run : TreeAncestorRun parent target (some current) false) :
    ¬ Reach (treeParentEdge parent) target current := by
  have general : ∀ (node : Option N) answer, TreeAncestorRun parent target node answer →
      answer = false → ∀ current, node = some current → ¬ Reach (treeParentEdge parent) target current := by
    intro node answer execution
    induction execution with
    | nil => intro _ current impossible; cases impossible
    | hit => intro impossible; cases impossible
    | @miss node answer different rest ih =>
      intro returned current same walk
      cases same
      cases walk with
      | refl => exact different rfl
      | @tail previous finish earlier edge => exact ih returned previous edge earlier
  exact general _ false run rfl current rfl

theorem treeAncestorRun_value (parent : N → Option N) (target current : N)
    (answer : Bool) (run : TreeAncestorRun parent target (some current) answer) :
    answer = true ↔ Reach (treeParentEdge parent) target current := by
  cases answer with
  | false => simp only [Bool.false_eq_true, false_iff]; exact treeAncestorRun_false _ _ _ run
  | true =>
    obtain ⟨node, atNode, walk⟩ := treeAncestorRun_true _ _ _ run
    cases atNode
    exact ⟨fun _ => walk, fun _ => rfl⟩

inductive TreeLcaCollectRun (parent : N → Option N) :
    Option N → List N → List N → Prop where
  | nil (path : List N) : TreeLcaCollectRun parent none path path
  | step {node : N} {path result : List N}
      (rest : TreeLcaCollectRun parent (parent node) (node :: path) result) :
      TreeLcaCollectRun parent (some node) path result

inductive TreeLcaSeekRun (parent : N → Option N) (virtualRoot : N) (path : List N) :
    N → N → Prop where
  | stop (node : N) (stopped : node ∈ path ∨ node = virtualRoot) :
      TreeLcaSeekRun parent virtualRoot path node node
  | step {node previous result : N} (outside : node ∉ path)
      (nonRoot : node ≠ virtualRoot) (read : parent node = some previous)
      (rest : TreeLcaSeekRun parent virtualRoot path previous result) :
      TreeLcaSeekRun parent virtualRoot path node result

theorem treeLcaSeekRun_ancestor (parent : N → Option N) (virtualRoot : N) (path : List N)
    (source result : N) (run : TreeLcaSeekRun parent virtualRoot path source result) :
    Reach (treeParentEdge parent) result source := by
  induction run with
  | stop node stopped => exact .refl
  | step outside nonRoot read rest ih => exact .tail ih read

theorem treeLcaCollectRun_previous (parent : N → Option N) (node : Option N)
    (before after : List N) (run : TreeLcaCollectRun parent node before after) :
    ∀ item ∈ before, item ∈ after := by
  induction run with
  | nil path => exact fun _ member => member
  | step rest ih =>
    intro item member
    exact ih item (by simp [member])

variable {V : Type u}

@[expose] def jungleSourceParent (J : Jungle V) : Option V → Option (Option V)
  | none => none
  | some node => some (J.parent node)

@[expose] def attachedParent [DecidableEq V] (J : Jungle V) (x y : V) (node : V) : Option V :=
  if node = y then some x else J.parent node

@[expose] def attachedSourceParent [DecidableEq V] (J : Jungle V) (x y : V) :
    Option V → Option (Option V)
  | none => none
  | some node => some (attachedParent J x y node)

theorem attached_parent_target [DecidableEq V] (J : Jungle V) (x y : V) :
    attachedParent J x y y = some x := by
  simp [attachedParent]

theorem attached_parent_other [DecidableEq V] (J : Jungle V) (x y node : V)
    (different : node ≠ y) : attachedParent J x y node = J.parent node := by
  simp [attachedParent, different]

theorem attached_parent_strict [DecidableEq V] (J : Jungle V) (x y : V)
    (forwardCross : J.post (some x) < J.pre (some y)) (node : V) :
    J.pre (attachedParent J x y node) < J.pre (some node) := by
  by_cases target : node = y
  · subst node
    rw [attached_parent_target]
    exact Nat.lt_trans (J.interval_valid (some x)) forwardCross
  · rw [attached_parent_other J x y node target]
    exact J.parent_strict node

theorem jungleSourceParent_edge (J : Jungle V) (source target : Option V)
    (edge : treeParentEdge (jungleSourceParent J) source target) :
    J.pre source < J.pre target := by
  cases target with
  | none => cases edge
  | some node =>
    have atParent : J.parent node = source := Option.some.inj edge
    rw [← atParent]
    exact J.parent_strict node

theorem attachedSourceParent_edge [DecidableEq V] (J : Jungle V) (x y : V)
    (forwardCross : J.post (some x) < J.pre (some y)) (source target : Option V)
    (edge : treeParentEdge (attachedSourceParent J x y) source target) :
    J.pre source < J.pre target := by
  cases target with
  | none => cases edge
  | some node =>
    have atParent : attachedParent J x y node = source := Option.some.inj edge
    rw [← atParent]
    exact attached_parent_strict J x y forwardCross node

theorem treeParent_reach_rank (parent : N → Option N) (rank : N → Nat)
    (strict : ∀ source target, treeParentEdge parent source target → rank source < rank target)
    (source target : N) (walk : Reach (treeParentEdge parent) source target) :
    rank source ≤ rank target := by
  induction walk with
  | refl => exact Nat.le_refl _
  | @tail middle finish earlier edge ih => exact Nat.le_trans ih (Nat.le_of_lt (strict _ _ edge))

/-- The source read recursion actually terminates on the computed attached
    parent map. No parent-walk outcome is supplied as a constructor premise. -/
theorem attached_ancestorRun_exists [DecidableEq V] (J : Jungle V) (x y : V)
    (forwardCross : J.post (some x) < J.pre (some y)) (target current : Option V) :
    ∃ answer, TreeAncestorRun (attachedSourceParent J x y) target (some current) answer := by
  by_cases same : current = target
  · subst current
    exact ⟨true, .hit⟩
  · cases current with
    | none => exact ⟨false, .miss same .nil⟩
    | some node =>
      obtain ⟨answer, run⟩ := attached_ancestorRun_exists J x y forwardCross target
        (attachedParent J x y node)
      exact ⟨answer, .miss same run⟩
termination_by J.pre current
decreasing_by exact attached_parent_strict J x y forwardCross node

theorem jungle_ancestorRun_exists [DecidableEq V] (J : Jungle V)
    (target current : Option V) :
    ∃ answer, TreeAncestorRun (jungleSourceParent J) target (some current) answer := by
  by_cases same : current = target
  · subst current
    exact ⟨true, .hit⟩
  · cases current with
    | none => exact ⟨false, .miss same .nil⟩
    | some node =>
      obtain ⟨answer, run⟩ := jungle_ancestorRun_exists J target (J.parent node)
      exact ⟨answer, .miss same run⟩
termination_by J.pre current
decreasing_by exact J.parent_strict node

theorem attached_lca_initial_guard_false [DecidableEq V] (J : Jungle V) (x y : V)
    (forwardCross : J.post (some x) < J.pre (some y)) (path : List (Option V))
    (result : Option V) (lcaSeek : TreeLcaSeekRun (jungleSourceParent J) none path (some x) result) :
    TreeAncestorRun (attachedSourceParent J x y) (some y) (some result) false := by
  have oldAncestor := treeLcaSeekRun_ancestor _ none path (some x) result lcaSeek
  have rootBefore := treeParent_reach_rank _ J.pre (jungleSourceParent_edge J) _ _ oldAncestor
  obtain ⟨answer, run⟩ := attached_ancestorRun_exists J x y forwardCross (some y) result
  cases answer with
  | false => exact run
  | true =>
    have newAncestor := (treeAncestorRun_value _ (some y) result true run).mp rfl
    have targetBefore := treeParent_reach_rank _ J.pre (attachedSourceParent_edge J x y forwardCross)
      _ _ newAncestor
    have sourceInterval := J.interval_valid (some x)
    omega

end LNF.Reducible.DfsD3
