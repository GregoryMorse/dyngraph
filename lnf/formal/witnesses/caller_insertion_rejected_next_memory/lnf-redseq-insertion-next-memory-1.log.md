Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[415/415] Compile LNF.Reducible.SourceRedSeqInsertionRollbackNextMemory
LNF/Reducible/SourceRedSeqInsertionRollbackNextMemory.lean:55:74: error: Invalid argument name `pred` for function `sourceDfsOuterCallEnvironment_deletionBindings`

Hint: Perhaps you meant one of the following parameter names:
  • `N`: p̵r̵e̵d̵N̲
  • `heap`: h̲e̲a̲pr̵e̵d̵
  • `layout`: p̵r̵e̵d̵l̲a̲y̲o̲u̲t̲
  • `source`: p̵r̵e̵d̵s̲o̲u̲r̲c̲e̲
  • `target`: p̵r̵e̵d̵t̲a̲r̲g̲e̲t̲
  • `tuple`: p̵r̵e̵d̵t̲u̲p̲l̲e̲
  • `predecessor`: prede̲c̲e̲s̲s̲o̲r̲
  • `env`: p̵r̵e̵d̵e̲n̲v̲
  • `operands`: p̵r̵e̵d̵o̲p̲e̲r̲a̲n̲d̲s̲
  • `run`: p̵r̵e̵d̵r̲u̲n̲
LNF/Reducible/SourceRedSeqInsertionRollbackNextMemory.lean:44:85: error: unsolved goals
V : Type u
J : Jungle V
x y : V
layout : SourceLoopLayout (Option V)
caller : SourceRedSeqStateLayout
successors : Option V → List (Option V)
original inserted after : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
capture : SourceLnfClosureCapture
data : DfsSnapshotPayload
successor predecessor : Nat
callerMemory : SourceJointCallerMemory original caller
domain : SourceCallerGraphDomain original caller
treeAddress : caller.dfs.tree = layout.children.tree
childrenAddress : caller.dfs.successors = layout.children.dictionary
intervalAddress : caller.intervals = layout.intervals
reverseAddress : caller.reverse = layout.reverse
graphAddress : caller.successors = layout.graph
memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock
parents : tree.parent = jungleSourceParent J
pre : clock.pre = J.pre
post : clock.post = J.post
reads : DfsSnapshotReads original.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data
mode :
  readAttribute original.heap (Value.reference layout.children.tree) "use_depth" = some (Value.boolean false) →
    readAttribute original.heap (Value.reference layout.children.tree) "level" = none
successorRead :
  readSubscript original.heap (Value.reference caller.successors) (Value.integer (layout.children.label (some x))) =
    some (Value.reference successor)
predecessorRead :
  readSubscript original.heap (Value.reference caller.predecessors) (Value.integer (layout.children.label (some y))) =
    some (Value.reference predecessor)
successorAbsent :
  nativeIntSetContains original.heap (Value.reference successor) (layout.children.label (some y)) = some false
predecessorAbsent :
  nativeIntSetContains original.heap (Value.reference predecessor) (layout.children.label (some x)) = some false
insert :
  SourceCallerEdgeRun NativeGraphSetMethod.add caller.successors caller.predecessors (layout.children.label (some x))
    (layout.children.label (some y)) original inserted
rollback :
  SourceRedSeqInsertionRollbackRun caller capture (layout.children.label (some x)) (layout.children.label (some y)) data
    inserted after
nextSource nextTarget : V
childCell intervalCell : Option V → Nat
current : Option V → List (Option V)
finalMemory :
  SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some x) (some y) current after env tree
    clock
members : ∀ (a b : V), some b ∈ current (some a) ↔ some b ∈ successors (some a)
finalParents : tree.parent = jungleSourceParent J
finalPre : clock.pre = J.pre
finalPost : clock.post = J.post
finalCaller : SourceJointCallerMemory after caller
finalDomain : SourceCallerGraphDomain after caller
operands :
  sourceCallerDfsOperands after.heap caller.dfsTuple = some (layout.children.tree, layout.intervals, layout.reverse)
nextEnv : Environment
evaluated :
  sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph (layout.children.label (some nextSource))
      (layout.children.label (some nextTarget)) =
    some nextEnv
bindings : SourceOuterBindings nextEnv layout (some nextSource) (some nextTarget)
⊢ ∃ childCell intervalCell current nextEnv,
    sourceDfsOuterCallEnvironment after.heap caller.dfsTuple layout.graph (layout.children.label (some nextSource))
          (layout.children.label (some nextTarget)) =
        some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
          current after nextEnv tree clock ∧
        SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
            current after (bindEnvironment nextEnv "pred" (Value.reference caller.predecessors)) tree clock ∧
          (∀ (a b : V), some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
            tree.parent = jungleSourceParent J ∧
              clock.pre = J.pre ∧
                clock.post = J.post ∧ SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqInsertionRollbackNextMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqInsertionRollbackNextMemory.log
