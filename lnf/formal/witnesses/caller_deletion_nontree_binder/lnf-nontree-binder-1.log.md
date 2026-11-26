Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[413/413] Compile LNF.Reducible.SourceRedSeqDeletionNonTreeBinder
LNF/Reducible/SourceRedSeqDeletionNonTreeBinder.lean:81:69: error: Application type mismatch: The argument
  run
has type
  SourceLnfDeletionCallbackRun (sourceJointCallerCapture caller capture) caller.lnf x y forward moved before after
    outcome
but is expected to have type
  SourceLnfInsertionCallbackRun (sourceJointCallerCapture caller ?m.40) caller.lnf ?m.41 ?m.42 ?m.43 before ?m.38 ?m.44
in the application
  sourceJointCallerMemory_insertion callerMemory run
LNF/Reducible/SourceRedSeqDeletionNonTreeBinder.lean:79:83: error: unsolved goals
N : Type
layout : SourceLoopLayout N
caller : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
root source target : N
successors : N → List N
before after : OwnedHeap
env : Environment
tree : HybridTree N
clock : HybridClock N
x y : Int
forward : Bool
moved : Value
outcome : SourceLnfDeletionOutcome
callerMemory : SourceJointCallerMemory before caller
treeAddress : layout.children.tree = caller.dfs.tree
childrenAddress : layout.children.dictionary = caller.dfs.successors
intervalAddress : layout.intervals = caller.intervals
reverseAddress : layout.reverse = caller.reverse
graphAddress : layout.graph = caller.successors
memory : SourceOuterMemory layout root source target successors before env tree clock
run :
  SourceLnfDeletionCallbackRun (sourceJointCallerCapture caller capture) caller.lnf x y forward moved before after
    outcome
result :
  CallerGraphStorage after (sourceJointCallerCapture caller capture).tree caller.dfs.successors
      (sourceJointCallerCapture caller capture).overlay.intervals caller.reverse caller.successors
      (sourceJointCallerCapture caller capture).pred ∧
    SourceLnfStateMemory after caller.lnf ∧ SourceLnfDeletionFrame before after
⊢ SourceOuterMemory layout root source target successors after env tree clock
LNF/Reducible/SourceRedSeqDeletionNonTreeBinder.lean:105:87: error(lean.invalidField): Invalid field `childField`: The environment does not contain `LNF.Reducible.DfsD3.ChildMemory.childField`, so it is not possible to project the field `childField` from an expression
  memory.hierarchy.hierarchy.children
of type
  ChildMemory before.owners before.heap layout.children (encodedChildren layout.children tree.children)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqDeletionNonTreeBinder; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqDeletionNonTreeBinder.log
