Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[273/273] Compile LNF.Reducible.SourceRedSeqInsertionComputedLayout
LNF/Reducible/SourceRedSeqInsertionComputedLayout.lean:22:21: error(lean.unknownIdentifier): Unknown identifier `sourceLnfOutsideFrame_clockPayload`
LNF/Reducible/SourceRedSeqInsertionComputedLayout.lean:20:83: error: unsolved goals
N : Type
layout : SourceLoopLayout N
root source target : N
successors : N → List N
before after : OwnedHeap
env : Environment
tree : HybridTree N
clock : HybridClock N
pred : Nat
storage :
  CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph
    pred
memory : SourceOuterMemory layout root source target successors before env tree clock
frame : SourceLnfOutsideFrame before after
treeFrame : OwnedTreeFrame before after
⊢ SourceOuterMemory layout root source target successors after env tree clock
LNF/Reducible/SourceRedSeqInsertionComputedLayout.lean:57:4: error: Type mismatch: After simplification, term
  result.left
 has type
  CallerGraphStorage after (sourceJointCallerCapture caller capture).tree caller.dfs.successors
    (sourceJointCallerCapture caller capture).overlay.intervals caller.reverse caller.successors
    (sourceJointCallerCapture caller capture).pred
but is expected to have type
  CallerGraphStorage after caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse caller.successors
    caller.predecessors
LNF/Reducible/SourceRedSeqInsertionComputedLayout.lean:115:81: error: Application type mismatch: The argument
  currentGraph
has type
  GraphInputReads dfser✝.heap (loopGraphLayout layout) none successors
but is expected to have type
  GraphInputReads produced.storage.heap (loopGraphLayout layout) ?m.318 ?m.319
in the application
  maintainedStorage_currentJoint (callerGraphStorage_successors shaped) rfl currentGraph

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqInsertionComputedLayout; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqInsertionComputedLayout.log
