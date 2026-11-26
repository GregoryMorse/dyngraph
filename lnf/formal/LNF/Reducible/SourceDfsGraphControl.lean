module

public import LNF.Reducible.SourceDfsHeapFirstGraph

public section

/-! Literal control after the first graph entry. Both candidate filters,
    initialized-empty versus pending frames, cached graph flags and index-
    before-push are retained. Visits and source-x's false initialized flag are
    outputs of source transitions, not assumed final-state properties. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

@[expose] def hybridWindowSubset (clock : HybridClock N) (node : N) : Prop :=
  clock.pre node ≤ clock.windowLow ∧ clock.windowHigh ≤ clock.post node

@[expose] def graphCandidateAllowed (state : HybridState N) (frame : HybridFrame N) (child : N) : Prop :=
  hybridOverlap state.clock child ∧ child ∉ state.visited ∧
    (frame.graph = true → ¬ hybridWindowSubset state.clock child)

@[expose] def enteredModeFrame (frame : HybridFrame N) (snapshot : List N) (graph : Bool) : HybridFrame N :=
  { frame with children := some snapshot, graph := graph }

@[expose] def graphCandidateWindow (state : HybridState N) (frame : HybridFrame N) (child : N) : HybridClock N :=
  if frame.graph then { state.clock with windowHigh := max state.clock.windowHigh (state.clock.post child) }
  else state.clock

inductive GraphContinuationStep [DecidableEq N] (target : N) : HybridState N → HybridState N → Prop where
  | enter {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {snapshot : List N} {graph : Bool} (top : state.stack = frame :: rest) (pending : frame.children = none) :
      GraphContinuationStep target state
        { hybridEntry state target frame.node with stack := enteredModeFrame frame snapshot graph :: rest }
  | finish {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)} {children : List N}
      (top : state.stack = frame :: rest) (initialized : frame.children = some children)
      (exhausted : children.length ≤ frame.index) :
      GraphContinuationStep target state (hybridExit state frame.node rest)
  | skip {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {children : List N} {child : N} (top : state.stack = frame :: rest)
      (initialized : frame.children = some children) (read : children[frame.index]? = some child)
      (excluded : ¬ graphCandidateAllowed state frame child) :
      GraphContinuationStep target state { state with stack := advanceHybridFrame frame :: rest }
  | push {state : HybridState N} {frame : HybridFrame N} {rest : List (HybridFrame N)}
      {children : List N} {child : N} (top : state.stack = frame :: rest)
      (initialized : frame.children = some children) (read : children[frame.index]? = some child)
      (allowed : graphCandidateAllowed state frame child) :
      GraphContinuationStep target state
        { state with stack := pendingFrame child :: advanceHybridFrame frame :: rest
                     clock := graphCandidateWindow state frame child }

structure ProtectedGraphControl (source target : N) (state : HybridState N) : Prop where
  sourceVisited : source ∈ state.visited
  targetVisited : target ∈ state.visited
  sourceFrames : ∀ frame ∈ state.stack, frame.node = source →
    FrameEntered frame ∧ frame.graph = false

theorem graphControl_pending_notSource {source target : N} {state : HybridState N}
    (protectedState : ProtectedGraphControl source target state) (frame : HybridFrame N)
    (member : frame ∈ state.stack) (pending : frame.children = none) : frame.node ≠ source := by
  intro same
  obtain ⟨⟨children, initialized⟩, _⟩ := protectedState.sourceFrames frame member same
  rw [pending] at initialized
  cases initialized

theorem graphControl_graph_notSource {source target : N} {state : HybridState N}
    (protectedState : ProtectedGraphControl source target state) (frame : HybridFrame N)
    (member : frame ∈ state.stack) (mode : frame.graph = true) : frame.node ≠ source := by
  intro same
  have cached := (protectedState.sourceFrames frame member same).2
  rw [mode] at cached
  cases cached

theorem graphControl_candidate_notProtected {source target : N} {state : HybridState N}
    (protectedState : ProtectedGraphControl source target state) (frame : HybridFrame N) (child : N)
    (allowed : graphCandidateAllowed state frame child) : child ≠ source ∧ child ≠ target := by
  exact ⟨fun same => allowed.2.1 (same ▸ protectedState.sourceVisited),
    fun same => allowed.2.1 (same ▸ protectedState.targetVisited)⟩

theorem graphControl_step [DecidableEq N] {source target : N} {before after : HybridState N}
    (protectedState : ProtectedGraphControl source target before)
    (run : GraphContinuationStep target before after) : ProtectedGraphControl source target after := by
  cases run with
  | @enter frame rest snapshot graph top pending =>
    have different := graphControl_pending_notSource protectedState frame (by simp [top]) pending
    refine ⟨?_, ?_, ?_⟩
    · simp [hybridEntry_visited, protectedState.sourceVisited]
    · simp [hybridEntry_visited, protectedState.targetVisited]
    · intro current member same
      simp only [List.mem_cons] at member
      rcases member with equal | lower
      · subst current
        exact False.elim (different same)
      · exact protectedState.sourceFrames current (by simp [top, lower]) same
  | @finish frame rest children top initialized exhausted =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [hybridExit_visited] using protectedState.sourceVisited
    · simpa [hybridExit_visited] using protectedState.targetVisited
    · intro current member same
      have lower : current ∈ rest := by simpa [hybridExit_stack] using member
      exact protectedState.sourceFrames current (by simp [top, lower]) same
  | @skip frame rest children child top initialized read excluded =>
    refine ⟨protectedState.sourceVisited, protectedState.targetVisited, ?_⟩
    intro current member same
    simp only [List.mem_cons] at member
    rcases member with equal | lower
    · subst current
      exact protectedState.sourceFrames frame (by simp [top]) same
    · exact protectedState.sourceFrames current (by simp [top, lower]) same
  | @push frame rest children child top initialized read allowed =>
    have different := (graphControl_candidate_notProtected protectedState frame child allowed).1
    refine ⟨protectedState.sourceVisited, protectedState.targetVisited, ?_⟩
    intro current member same
    simp only [List.mem_cons] at member
    rcases member with equal | equal | lower
    · subst current
      exact False.elim (different same)
    · subst current
      exact protectedState.sourceFrames frame (by simp [top]) same
    · exact protectedState.sourceFrames current (by simp [top, lower]) same

theorem graphControl_run [DecidableEq N] {source target : N} {before after : HybridState N}
    (protectedState : ProtectedGraphControl source target before)
    (run : Reach (GraphContinuationStep target) before after) : ProtectedGraphControl source target after := by
  induction run with
  | refl => exact protectedState
  | tail earlier step ih => exact graphControl_step ih step

theorem firstGraph_controlProtected [DecidableEq N] (tree : HybridTree N) (source target root : N)
    (different : target ≠ source)
    (consistent : ∀ node child, child ∈ tree.children node → tree.parent child = some node)
    (targetParent : tree.parent target = some source)
    (initialGuard : TreeAncestorRun tree.parent target (some root) false)
    (clock : HybridClock N) (state : HybridState N)
    (run : Reach (HybridTreePrefixStep tree target) (hybridInitial root clock) state)
    (frame : HybridFrame N) (rest : List (HybridFrame N)) (top : state.stack = frame :: rest)
    (guard : TreeAncestorRun tree.parent target (some frame.node) true) (snapshot : List N) :
    ProtectedGraphControl source target
      { hybridEntry state target frame.node with stack := enteredModeFrame frame snapshot true :: rest } := by
  obtain ⟨atTarget, beforeSource, afterSource, afterTarget⟩ := hybridPrefix_firstGraph_target
    tree source target root consistent targetParent initialGuard clock state run frame rest top guard
  have prefixState := hybridPrefix_run tree target root consistent clock state run
  refine ⟨afterSource, afterTarget, ?_⟩
  intro current member same
  simp only [List.mem_cons] at member
  rcases member with equal | lower
  · subst current
    exact False.elim (different (atTarget.symm.trans same))
  · exact ⟨prefixState.lowerEntered frame rest top current lower,
      prefixState.graphFalse current (by simp [top, lower])⟩

end LNF.Reducible.DfsD3
