module

public import LNF.Reducible.SourceDfsFirstGraphPath

public section

/-! Literal private-record/stack effects of the hybrid's tree-search prefix.
    List head is Python stack[-1]; the remaining list reverses Python's lower
    stack order. None children is distinct from Some [], exactly as in source.
    Visited is represented by membership in a finite list; add conses a trace
    occurrence, without asserting Python set iteration order or physical cost.
    Tree data is the current ordinary tree view before the first graph-search
    frame. Its coupling to concrete owned heap buffers is a separate task. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

universe u
variable {N : Type u}

structure HybridTree (N : Type u) where
  parent : N → Option N
  children : N → List N

structure HybridFrame (N : Type u) where
  node : N
  children : Option (List N)
  index : Nat
  graph : Bool

structure HybridClock (N : Type u) where
  pre : N → Nat
  post : N → Nat
  reverse : Nat → Option N
  time : Nat
  windowLow : Nat
  windowHigh : Nat

structure HybridState (N : Type u) where
  stack : List (HybridFrame N)
  visited : List N
  clock : HybridClock N

@[expose] def pendingFrame (node : N) : HybridFrame N := ⟨node, none, 0, false⟩

@[expose] def hybridInitial (root : N) (clock : HybridClock N) : HybridState N :=
  ⟨[pendingFrame root], [], clock⟩

@[expose] def hybridOverlap (clock : HybridClock N) (node : N) : Prop :=
  clock.pre node ≤ clock.windowHigh ∧ clock.windowLow ≤ clock.post node

@[expose] def hybridEntry [DecidableEq N] (state : HybridState N) (target node : N) : HybridState N :=
  let entered := { state with visited := node :: state.visited }
  if state.clock.pre node ≥ state.clock.pre target then
    { entered with clock :=
      { state.clock with
        pre := fun current => if current = node then state.clock.time else state.clock.pre current
        reverse := fun stamp => if stamp = state.clock.time then some node else state.clock.reverse stamp
        time := state.clock.time + 1 } }
  else entered

@[expose] def hybridExit [DecidableEq N] (state : HybridState N) (node : N) (rest : List (HybridFrame N)) : HybridState N :=
  let exited := { state with stack := rest }
  if state.clock.post node ≤ state.clock.windowHigh then
    { exited with clock :=
      { state.clock with
        post := fun current => if current = node then state.clock.time else state.clock.post current
        reverse := fun stamp => if stamp = state.clock.time then some node else state.clock.reverse stamp
        time := state.clock.time + 1 } }
  else exited

@[expose] def enteredTreeFrame (tree : HybridTree N) (frame : HybridFrame N) : HybridFrame N :=
  { frame with children := some (tree.children frame.node), graph := false }

@[expose] def advanceHybridFrame (frame : HybridFrame N) : HybridFrame N :=
  { frame with index := frame.index + 1 }

inductive HybridTreePrefixStep [DecidableEq N] (tree : HybridTree N) (target : N) :
    HybridState N → HybridState N → Prop where
  | enter {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      (top : state.stack = frame :: rest) (pending : frame.children = none)
      (guard : TreeAncestorRun tree.parent target (some frame.node) false) :
      HybridTreePrefixStep tree target state
        { hybridEntry state target frame.node with stack := enteredTreeFrame tree frame :: rest }
  | finish {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {children : List N} (top : state.stack = frame :: rest)
      (initialized : frame.children = some children) (exhausted : children.length ≤ frame.index) :
      HybridTreePrefixStep tree target state (hybridExit state frame.node rest)
  | skip {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {children : List N} {child : N} (top : state.stack = frame :: rest)
      (initialized : frame.children = some children) (treeMode : frame.graph = false)
      (read : children[frame.index]? = some child)
      (skip : ¬ (hybridOverlap state.clock child ∧ child ∉ state.visited)) :
      HybridTreePrefixStep tree target state
        { state with stack := advanceHybridFrame frame :: rest }
  | push {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {children : List N} {child : N} (top : state.stack = frame :: rest)
      (initialized : frame.children = some children) (treeMode : frame.graph = false)
      (read : children[frame.index]? = some child)
      (overlap : hybridOverlap state.clock child) (fresh : child ∉ state.visited) :
      HybridTreePrefixStep tree target state
        { state with stack := pendingFrame child :: advanceHybridFrame frame :: rest }

inductive HybridStackPath (parent : N → Option N) (root : N) : List (HybridFrame N) → Prop where
  | empty : HybridStackPath parent root []
  | root (frame : HybridFrame N) (atRoot : frame.node = root) : HybridStackPath parent root [frame]
  | child {first second : HybridFrame N} {rest : List (HybridFrame N)}
      (lower : HybridStackPath parent root (second :: rest))
      (edge : parent first.node = some second.node) :
      HybridStackPath parent root (first :: second :: rest)

@[expose] def FrameEntered (frame : HybridFrame N) : Prop := ∃ children, frame.children = some children

structure HybridPrefixInvariant (tree : HybridTree N) (target root : N) (state : HybridState N) : Prop where
  path : HybridStackPath tree.parent root state.stack
  graphFalse : ∀ frame ∈ state.stack, frame.graph = false
  snapshot : ∀ frame ∈ state.stack, ∀ children,
    frame.children = some children → children = tree.children frame.node
  guard : ∀ frame ∈ state.stack, FrameEntered frame →
    TreeAncestorRun tree.parent target (some frame.node) false
  visited : ∀ frame ∈ state.stack, FrameEntered frame → frame.node ∈ state.visited
  lowerEntered : ∀ first rest, state.stack = first :: rest → ∀ frame ∈ rest, FrameEntered frame

theorem hybridEntry_stack [DecidableEq N] (state : HybridState N) (target node : N) :
    (hybridEntry state target node).stack = state.stack := by
  unfold hybridEntry
  split <;> rfl

theorem hybridEntry_visited [DecidableEq N] (state : HybridState N) (target node : N) :
    (hybridEntry state target node).visited = node :: state.visited := by
  unfold hybridEntry
  split <;> rfl

theorem hybridExit_stack [DecidableEq N] (state : HybridState N) (node : N)
    (rest : List (HybridFrame N)) : (hybridExit state node rest).stack = rest := by
  unfold hybridExit
  split <;> rfl

theorem hybridExit_visited [DecidableEq N] (state : HybridState N) (node : N)
    (rest : List (HybridFrame N)) : (hybridExit state node rest).visited = state.visited := by
  unfold hybridExit
  split <;> rfl

theorem hybridPrefix_initial (tree : HybridTree N) (target root : N) (clock : HybridClock N) :
    HybridPrefixInvariant tree target root (hybridInitial root clock) := by
  constructor
  · exact .root _ rfl
  · intro frame member
    simp only [hybridInitial, List.mem_singleton] at member
    subst frame
    rfl
  · intro frame member children initialized
    simp only [hybridInitial, List.mem_singleton] at member
    subst frame
    cases initialized
  · intro frame member initialized
    simp only [hybridInitial, List.mem_singleton] at member
    subst frame
    obtain ⟨children, impossible⟩ := initialized
    cases impossible
  · intro frame member initialized
    simp only [hybridInitial, List.mem_singleton] at member
    subst frame
    obtain ⟨children, impossible⟩ := initialized
    cases impossible
  · intro first rest same frame member
    simp only [hybridInitial, List.cons.injEq] at same
    rw [← same.2] at member
    cases member

end LNF.Reducible.DfsD3
