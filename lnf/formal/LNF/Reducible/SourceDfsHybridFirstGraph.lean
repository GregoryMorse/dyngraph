module

public import LNF.Reducible.SourceDfsHybridPrefixInvariant

public section

/-! Extract the first graph-search path from reachable private stack records.
    The path and earlier visited set are conclusions, not caller certificates.
    Concrete shared-heap/owned-buffer refinement of the current tree view remains
    separate from this universal source data-role control theorem. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

open ReducibleFlow.Formal
universe u
variable {N : Type u}

def hybridEarlierNodes (rest : List (HybridFrame N)) : List N := rest.reverse.map HybridFrame.node

theorem hybridStackPath_extend (parent : N → Option N) (target root : N)
    (first : HybridFrame N) (rest : List (HybridFrame N))
    (path : HybridStackPath parent root (first :: rest))
    (guards : ∀ frame ∈ rest, TreeAncestorRun parent target (some frame.node) false)
    (finish : N) (later : List N)
    (continuation : FirstGraphPathRun parent target first.node finish later) :
    FirstGraphPathRun parent target root finish (hybridEarlierNodes rest ++ later) := by
  have general : ∀ stack, HybridStackPath parent root stack →
      ∀ first rest, stack = first :: rest →
      (∀ frame ∈ rest, TreeAncestorRun parent target (some frame.node) false) →
      ∀ finish later, FirstGraphPathRun parent target first.node finish later →
        FirstGraphPathRun parent target root finish (hybridEarlierNodes rest ++ later) := by
    intro stack execution
    induction execution with
    | empty => intro first rest impossible; cases impossible
    | root frame atRoot =>
      intro first rest same guards finish later continuation
      have parts := List.cons.inj same
      cases parts.1
      cases parts.2
      simpa [hybridEarlierNodes, atRoot] using continuation
    | @child first second rest lower edge ih =>
      intro top tail same guards finish later continuation
      have parts := List.cons.inj same
      cases parts.1
      cases parts.2
      have secondGuard := guards second (by simp)
      have remaining : ∀ frame ∈ rest, TreeAncestorRun parent target (some frame.node) false := by
        intro frame member
        exact guards frame (by simp [member])
      have next := ih second rest rfl remaining finish (second.node :: later)
        (FirstGraphPathRun.tree secondGuard edge continuation)
      simpa [hybridEarlierNodes, List.reverse_cons, List.map_append, List.append_assoc] using next
  exact general _ path first rest rfl guards finish later continuation

theorem hybridPrefix_extract_firstGraph [DecidableEq N] (tree : HybridTree N) (target root : N)
    (consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node)
    (clock : HybridClock N) (state : HybridState N)
    (run : Reach (HybridTreePrefixStep tree target) (hybridInitial root clock) state)
    (frame : HybridFrame N) (rest : List (HybridFrame N))
    (top : state.stack = frame :: rest)
    (guard : TreeAncestorRun tree.parent target (some frame.node) true) :
    FirstGraphPathRun tree.parent target root frame.node (hybridEarlierNodes rest) ∧
      ∀ node ∈ hybridEarlierNodes rest, node ∈ state.visited := by
  have current := hybridPrefix_run tree target root consistent clock state run
  have lowerGuards : ∀ lower ∈ rest, TreeAncestorRun tree.parent target (some lower.node) false := by
    intro lower member
    exact current.guard lower (by simp [top, member]) (current.lowerEntered frame rest top lower member)
  constructor
  · have path : HybridStackPath tree.parent root (frame :: rest) := by
      simpa [top] using current.path
    simpa using hybridStackPath_extend tree.parent target root frame rest path lowerGuards frame.node []
      (FirstGraphPathRun.graph frame.node guard)
  · intro node member
    obtain ⟨lower, lowerMember, sameNode⟩ := List.mem_map.mp member
    have memberRest : lower ∈ rest := by simpa using lowerMember
    rw [← sameNode]
    exact current.visited lower (by simp [top, memberRest])
      (current.lowerEntered frame rest top lower memberRest)

theorem hybridPrefix_firstGraph_target [DecidableEq N] (tree : HybridTree N)
    (x y root : N) (consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node)
    (targetParent : tree.parent y = some x)
    (initialGuard : TreeAncestorRun tree.parent y (some root) false)
    (clock : HybridClock N) (state : HybridState N)
    (run : Reach (HybridTreePrefixStep tree y) (hybridInitial root clock) state)
    (frame : HybridFrame N) (rest : List (HybridFrame N))
    (top : state.stack = frame :: rest)
    (guard : TreeAncestorRun tree.parent y (some frame.node) true) :
    frame.node = y ∧ x ∈ state.visited ∧
      x ∈ (hybridEntry state y frame.node).visited ∧ y ∈ (hybridEntry state y frame.node).visited := by
  obtain ⟨path, earlierVisited⟩ :=
    hybridPrefix_extract_firstGraph tree y root consistent clock state run frame rest top guard
  have first := firstGraphPath_target tree.parent x y root frame.node (hybridEarlierNodes rest)
    targetParent initialGuard path
  have sourceVisited := earlierVisited x first.2
  exact ⟨first.1, sourceVisited,
    by simp [hybridEntry_visited, sourceVisited], by simp [hybridEntry_visited, first.1]⟩

end LNF.Reducible.DfsD3
