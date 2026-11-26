module

public import LNF.Reducible.SourceDfsHybridPrefix

public section

/-! Derive active stack paths from literal prefix transitions. The current
    tree's child/parent representation is ordinary input; no active path,
    visited prefix or desired after-state is supplied. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem hybridStackPath_replace_top (parent : N → Option N) (root : N)
    (first next : HybridFrame N) (rest : List (HybridFrame N))
    (sameNode : next.node = first.node) (path : HybridStackPath parent root (first :: rest)) :
    HybridStackPath parent root (next :: rest) := by
  cases path with
  | root frame atRoot => exact .root next (sameNode.trans atRoot)
  | child lower edge => exact .child lower (by simpa [sameNode] using edge)

theorem hybridStackPath_pop (parent : N → Option N) (root : N)
    (first : HybridFrame N) (rest : List (HybridFrame N))
    (path : HybridStackPath parent root (first :: rest)) : HybridStackPath parent root rest := by
  cases path with
  | root frame atRoot => exact .empty
  | child lower edge => exact lower

theorem hybridInvariant_replace_top (tree : HybridTree N) (target root : N)
    (before after : HybridState N) (first next : HybridFrame N) (rest : List (HybridFrame N))
    (current : HybridPrefixInvariant tree target root before)
    (beforeTop : before.stack = first :: rest) (afterTop : after.stack = next :: rest)
    (node : next.node = first.node) (graph : next.graph = false)
    (snapshot : ∀ children, next.children = some children → children = tree.children next.node)
    (guard : FrameEntered next → TreeAncestorRun tree.parent target (some next.node) false)
    (visited : FrameEntered next → next.node ∈ after.visited)
    (monotone : ∀ item ∈ before.visited, item ∈ after.visited) :
    HybridPrefixInvariant tree target root after := by
  constructor
  · rw [afterTop]
    apply hybridStackPath_replace_top _ _ first next rest node
    simpa [beforeTop] using current.path
  · intro frame member
    rw [afterTop, List.mem_cons] at member
    rcases member with rfl | lower
    · exact graph
    · exact current.graphFalse frame (by simp [beforeTop, lower])
  · intro frame member children initialized
    rw [afterTop, List.mem_cons] at member
    rcases member with rfl | lower
    · exact snapshot children initialized
    · exact current.snapshot frame (by simp [beforeTop, lower]) children initialized
  · intro frame member initialized
    rw [afterTop, List.mem_cons] at member
    rcases member with rfl | lower
    · exact guard initialized
    · exact current.guard frame (by simp [beforeTop, lower]) initialized
  · intro frame member initialized
    rw [afterTop, List.mem_cons] at member
    rcases member with rfl | lower
    · exact visited initialized
    · exact monotone _ (current.visited frame (by simp [beforeTop, lower]) initialized)
  · intro head tail same frame member
    rw [afterTop] at same
    have tails := (List.cons.inj same).2
    apply current.lowerEntered first rest beforeTop frame
    simpa [tails] using member

theorem hybridInvariant_advance (tree : HybridTree N) (target root : N)
    (before : HybridState N) (first : HybridFrame N) (rest : List (HybridFrame N))
    (current : HybridPrefixInvariant tree target root before)
    (top : before.stack = first :: rest) :
    HybridPrefixInvariant tree target root { before with stack := advanceHybridFrame first :: rest } := by
  apply hybridInvariant_replace_top tree target root before _ first (advanceHybridFrame first) rest current top rfl rfl
  · exact current.graphFalse first (by simp [top])
  · intro children initialized
    exact current.snapshot first (by simp [top]) children initialized
  · intro initialized
    exact current.guard first (by simp [top]) initialized
  · intro initialized
    exact current.visited first (by simp [top]) initialized
  · exact fun _ member => member

theorem hybridPrefix_step [DecidableEq N] (tree : HybridTree N) (target root : N)
    (consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node)
    (before after : HybridState N) (current : HybridPrefixInvariant tree target root before)
    (step : HybridTreePrefixStep tree target before after) :
    HybridPrefixInvariant tree target root after := by
  cases step with
  | @enter frame rest top pending guard =>
    apply hybridInvariant_replace_top tree target root before _ frame (enteredTreeFrame tree frame) rest current top rfl rfl rfl
    · intro children initialized
      exact (Option.some.inj initialized).symm
    · exact fun _ => guard
    · intro _
      simp [hybridEntry_visited, enteredTreeFrame]
    · intro item member
      simp [hybridEntry_visited, member]
  | @finish frame rest children top initialized exhausted =>
    constructor
    · rw [hybridExit_stack]
      apply hybridStackPath_pop _ _ frame rest
      simpa [top] using current.path
    · intro lower member
      rw [hybridExit_stack] at member
      exact current.graphFalse lower (by simp [top, member])
    · intro lower member values read
      rw [hybridExit_stack] at member
      exact current.snapshot lower (by simp [top, member]) values read
    · intro lower member entered
      rw [hybridExit_stack] at member
      exact current.guard lower (by simp [top, member]) entered
    · intro lower member entered
      rw [hybridExit_stack] at member
      rw [hybridExit_visited]
      exact current.visited lower (by simp [top, member]) entered
    · intro head tail afterTop lower member
      rw [hybridExit_stack] at afterTop
      apply current.lowerEntered frame rest top lower
      simp [afterTop, member]
  | @skip frame rest children child top initialized treeMode read skip =>
    exact hybridInvariant_advance tree target root before frame rest current top
  | @push frame rest children child top initialized treeMode read overlap fresh =>
    let advanced : HybridState N := { before with stack := advanceHybridFrame frame :: rest }
    have old := hybridInvariant_advance tree target root before frame rest current top
    have member : child ∈ children := by
      obtain ⟨indexBound, atIndex⟩ := List.getElem?_eq_some_iff.mp read
      exact List.mem_of_getElem atIndex
    have exactChildren := current.snapshot frame (by simp [top]) children initialized
    have edge : tree.parent child = some frame.node :=
      consistent frame.node child (by simpa [exactChildren] using member)
    constructor
    · exact .child old.path edge
    · intro lower lowerMember
      simp only [List.mem_cons] at lowerMember
      rcases lowerMember with rfl | remaining
      · rfl
      · exact old.graphFalse lower (by simpa only [List.mem_cons] using remaining)
    · intro lower lowerMember values read
      simp only [List.mem_cons] at lowerMember
      rcases lowerMember with rfl | remaining
      · cases read
      · exact old.snapshot lower (by simpa only [List.mem_cons] using remaining) values read
    · intro lower lowerMember entered
      simp only [List.mem_cons] at lowerMember
      rcases lowerMember with rfl | remaining
      · obtain ⟨values, impossible⟩ := entered
        cases impossible
      · exact old.guard lower (by simpa only [List.mem_cons] using remaining) entered
    · intro lower lowerMember entered
      simp only [List.mem_cons] at lowerMember
      rcases lowerMember with rfl | remaining
      · obtain ⟨values, impossible⟩ := entered
        cases impossible
      · exact old.visited lower (by simpa only [List.mem_cons] using remaining) entered
    · intro head tail same lower lowerMember
      have tailSame := (List.cons.inj same).2
      rw [← tailSame, List.mem_cons] at lowerMember
      rcases lowerMember with rfl | remaining
      · exact ⟨children, initialized⟩
      · exact current.lowerEntered frame rest top lower remaining

theorem hybridPrefix_run [DecidableEq N] (tree : HybridTree N) (target root : N)
    (consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node)
    (clock : HybridClock N) (state : HybridState N)
    (run : Reach (HybridTreePrefixStep tree target) (hybridInitial root clock) state) :
    HybridPrefixInvariant tree target root state := by
  induction run with
  | refl => exact hybridPrefix_initial tree target root clock
  | @tail before after earlier step ih => exact hybridPrefix_step tree target root consistent before after ih step

end LNF.Reducible.DfsD3
