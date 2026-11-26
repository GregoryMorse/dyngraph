Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[414/414] Compile LNF.Reducible.SourceRedSeqDeletionNonTreeCleanup
LNF/Reducible/SourceRedSeqDeletionNonTreeCleanup.lean:11:78: error: unknown universe level `u`
LNF/Reducible/SourceRedSeqDeletionNonTreeCleanup.lean:91:5: warning: Variable name `graphAddress` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _graphAddress

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceRedSeqDeletionNonTreeCleanup.lean:148:19: error(lean.unknownIdentifier): Unknown identifier `sourceCallerNativeParent_semanticNonTree_survivingIncidence`
LNF/Reducible/SourceRedSeqDeletionNonTreeCleanup.lean:141:69: error: unsolved goals
V : Type
layout : SourceLoopLayout (Option V)
caller : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
root source target : V
C : Configuration V
successors : Option V → List (Option V)
before after : OwnedHeap
env : Environment
tree : HybridTree (Option V)
clock : HybridClock (Option V)
callerMemory : SourceJointCallerMemory before caller
domain : SourceCallerGraphDomain before caller
treeAddress : layout.children.tree = caller.dfs.tree
childrenAddress : layout.children.dictionary = caller.dfs.successors
intervalAddress : layout.intervals = caller.intervals
reverseAddress : layout.reverse = caller.reverse
graphAddress : layout.graph = caller.successors
memory : SourceOuterMemory layout none (some source) (some target) successors before env tree clock
parents : tree.parent = jungleSourceParent C.jungle
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
nonTree : tree.parent (some target) ≠ some (some source)
run :
  SourceRedSeqDeletionRun caller capture (layout.children.label (some root)) (layout.children.label (some source))
    (layout.children.label (some target)) before after (SourceRedSeqDeletionOutcome.returned true)
semanticNonTree : C.jungle.parent target ≠ some source
reads : GraphInputReads before.heap (loopGraphLayout layout) none successors
⊢ ∃ current,
    SourceOuterMemory layout none (some source) (some target) current after env tree clock ∧
      SourceJointCallerMemory after caller ∧
        ∀ (a b : V), some b ∈ current (some a) ↔ (a ≠ source ∨ b ≠ target) ∧ some b ∈ successors (some a)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqDeletionNonTreeCleanup; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqDeletionNonTreeCleanup.log
