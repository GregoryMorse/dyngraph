module

public import LNF.Reducible.SourceRedSeqInsertionRejectedExistingDomain

public section

/-! Arbitrarily long actual rejection histories, with semantic freshness at
 each call and a single rooted BEFORE configuration. No intermediate memory,
 native guards, saved payloads or AFTER configuration are assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

inductive SourceRedSeqRejectedCalls {V : Type u} (caller : SourceRedSeqStateLayout)
    (label : Option V → Int) (edges : V → V → Prop) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceRedSeqRejectedCalls caller label edges state state
  | step {before middle after : OwnedHeap} {source target : V} {capture : SourceLnfClosureCapture}
      (head : SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target))
        before middle (.returned false))
      (absent : ¬ edges source target)
      (tail : SourceRedSeqRejectedCalls caller label edges middle after) :
      SourceRedSeqRejectedCalls caller label edges before after

private theorem callerOuterMemory_rebind {V : Type u} {layout : SourceLoopLayout (Option V)}
    {caller : SourceRedSeqStateLayout} {state : OwnedHeap} {env : Environment} {x y : V}
    {successors : Option V → List (Option V)} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    (callerMemory : SourceJointCallerMemory state caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (memory : SourceOuterMemory layout none (some x) (some y) successors state env tree clock)
    (source target : V) :
    ∃ nextEnv, sourceDfsOuterCallEnvironment state.heap caller.dfsTuple layout.graph
      (layout.children.label (some source)) (layout.children.label (some target)) = some nextEnv ∧
      SourceOuterMemory layout none (some source) (some target) successors state nextEnv tree clock ∧
      SourceOuterMemory layout none (some source) (some target) successors state
        (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock := by
  have operands : sourceCallerDfsOperands state.heap caller.dfsTuple =
      some (layout.children.tree, layout.intervals, layout.reverse) := by
    simpa only [treeAddress, intervalAddress, reverseAddress] using sourceCallerDfsTupleMemory_operands callerMemory.dfsTuple
  have evaluatedExists : ∃ nextEnv, sourceDfsOuterCallEnvironment state.heap caller.dfsTuple layout.graph
      (layout.children.label (some source)) (layout.children.label (some target)) = some nextEnv := by
    simp [sourceDfsOuterCallEnvironment, operands]
  obtain ⟨nextEnv, evaluated⟩ := evaluatedExists
  have bindings := sourceDfsOuterCallEnvironment_bindings operands evaluated
  have deletionBindings := sourceDfsOuterCallEnvironment_deletionBindings (predecessor := caller.predecessors) operands evaluated
  exact ⟨nextEnv, evaluated,
    ⟨memory.live, memory.hierarchy, memory.events, memory.graph, memory.rootRead, memory.nilOnlyRoot, bindings⟩,
    ⟨memory.live, memory.hierarchy, memory.events, memory.graph, memory.rootRead, memory.nilOnlyRoot, deletionBindings⟩⟩

theorem sourceRedSeqRejectedCalls_nextMemory {V : Type u} {C : Configuration V} {root : V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout}
    {successors : Option V → List (Option V)} {original after : OwnedHeap}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {label : Option V → Int}
    (callerMemory : SourceJointCallerMemory original caller)
    (domain : SourceCallerGraphDomain original caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock)
    (parents : tree.parent = jungleSourceParent C.jungle) (pre : clock.pre = C.jungle.pre) (post : clock.post = C.jungle.post)
    (mode : readAttribute original.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute original.heap (.reference layout.children.tree) "level" = none)
    (edges : ∀ a b, C.edge a b ↔ some b ∈ successors (some a))
    (onlyRoot : ∀ node, C.jungle.parent node = none → node = root)
    (rootLabel : layout.children.label (some root) = 1)
    (labels : layout.children.label = label)
    (run : SourceRedSeqRejectedCalls caller label C.edge original after) (nextSource nextTarget : V) :
    after.heap caller.dfs.tree = original.heap caller.dfs.tree ∧
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V), ∃ nextEnv,
      sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after nextEnv tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after (bindEnvironment nextEnv "pred" (.reference caller.predecessors)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent C.jungle ∧ clock.pre = C.jungle.pre ∧ clock.post = C.jungle.post ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller := by
  induction run generalizing layout x y env successors with
  | done state =>
    obtain ⟨nextEnv, evaluated, nextMemory, deletionMemory⟩ :=
      callerOuterMemory_rebind callerMemory treeAddress intervalAddress reverseAddress memory nextSource nextTarget
    refine ⟨rfl, layout.children.cell, layout.intervalCell, successors, nextEnv, evaluated, ?_, ?_,
      fun _ _ => Iff.rfl, parents, pre, post, callerMemory, domain⟩
    · simpa only [relocatedOuterLayout] using nextMemory
    · simpa only [relocatedOuterLayout] using deletionMemory
  | @step before middle after source target capture head absent tail ih =>
    obtain ⟨headEnv, evaluatedHead, headMemory, headDeletion⟩ :=
      callerOuterMemory_rebind callerMemory treeAddress intervalAddress reverseAddress memory source target
    have headRun : SourceRedSeqInsertionRun caller capture (layout.children.label (some source))
        (layout.children.label (some target)) before middle (.returned false) := by
      simpa only [labels] using head
    have semanticAbsent : some target ∉ successors (some source) := fun member => absent ((edges source target).mpr member)
    obtain ⟨treeFrame, childCell, intervalCell, current, currentEnv, evaluated, currentMemory,
      currentDeletion, members, currentParents, currentPre, currentPost, currentCaller, currentDomain⟩ :=
      sourceRedSeqInsertionRun_rejectedExistingDomain callerMemory domain treeAddress childrenAddress
        intervalAddress reverseAddress graphAddress headMemory parents pre post mode
        (fun a b edge => (edges a b).mp edge) onlyRoot rootLabel semanticAbsent headRun source target
    have currentEdges : ∀ a b, C.edge a b ↔ some b ∈ current (some a) :=
      fun a b => (edges a b).trans (members a b).symm
    have currentMode : readAttribute middle.heap (.reference (relocatedOuterLayout layout childCell intervalCell).children.tree)
        "use_depth" = some (.boolean false) →
      readAttribute middle.heap (.reference (relocatedOuterLayout layout childCell intervalCell).children.tree) "level" = none := by
      simpa only [relocatedOuterLayout, ← treeAddress, readAttribute, treeFrame] using mode
    obtain ⟨lastFrame, lastChild, lastInterval, lastGraph, lastEnv, lastEval, lastMemory,
      lastDeletion, lastMembers, lastParents, lastPre, lastPost, lastCaller, lastDomain⟩ :=
      ih (layout := relocatedOuterLayout layout childCell intervalCell) currentCaller currentDomain treeAddress childrenAddress intervalAddress reverseAddress graphAddress
        currentMemory currentMode currentEdges rootLabel labels
    refine ⟨lastFrame.trans treeFrame, lastChild, lastInterval, lastGraph, lastEnv, lastEval,
      ?_, ?_, fun a b => (lastMembers a b).trans (members a b),
      lastParents, lastPre, lastPost, lastCaller, lastDomain⟩
    · simpa only [relocatedOuterLayout] using lastMemory
    · simpa only [relocatedOuterLayout] using lastDeletion

end LNF.Reducible.DfsD3
