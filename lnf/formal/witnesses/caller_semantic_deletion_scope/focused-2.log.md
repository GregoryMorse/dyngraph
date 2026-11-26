Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[396/396] Compile LNF.Reducible.SourceCallerSemanticDeletionScope
LNF/Reducible/SourceCallerSemanticDeletionScope.lean:77:4: error: don't know how to synthesize implicit argument `head`
  @SourceFixedVertexCompleteCallsDomain.deletion layout state after after ?m.122 (graph.label (some source))
    (graph.label (some target)) outcome ?m.126 (SourceRedSeqCompleteCallsHistory.done after) scope
    (SourceFixedVertexCompleteCallsDomain.done after)
context:
V : Type u
state after : OwnedHeap
capture : SourceLnfClosureCapture
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
C : Configuration V
root source target : V
parentAddress : Nat
parent : Int
outcome : SourceRedSeqDeletionOutcome
memory : SourceJointCallerMemory state layout
domain : SourceCallerGraphDomain state layout
different : layout.successors ≠ layout.predecessors
childField :
  readAttribute state.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
parentTyped : ∃ entries order, state.heap parentAddress = some (Object.dictionary entries order)
coverage : SourceCallerFixedVertexCoverage state layout
virtualLabel : graph.label none = 0
address : graph.dictionary = layout.successors
reads : GraphInputReads state.heap graph none successors
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
rootLabel : graph.label (some root) = 1
parentField : readAttribute state.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentAddress)
binding :
  readSubscript state.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (sourceNodeValue graph.label (some (C.jungle.parent target)))
actual :
  readSubscript state.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (Value.integer parent)
nonTree : C.jungle.parent target ≠ some source
run :
  SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) state after outcome
scope : SourceProtectedDeletionDomain state layout 1 (graph.label (some source)) (graph.label (some target)) outcome
⊢ SourceRedSeqDeletionRun layout ?m.122 1 (graph.label (some source)) (graph.label (some target)) state after outcome
LNF/Reducible/SourceCallerSemanticDeletionScope.lean:77:4: error: don't know how to synthesize implicit argument `capture`
  @SourceFixedVertexCompleteCallsDomain.deletion layout state after after ?m.122 (graph.label (some source))
    (graph.label (some target)) outcome ?m.126 (SourceRedSeqCompleteCallsHistory.done after) scope
    (SourceFixedVertexCompleteCallsDomain.done after)
context:
V : Type u
state after : OwnedHeap
capture : SourceLnfClosureCapture
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
C : Configuration V
root source target : V
parentAddress : Nat
parent : Int
outcome : SourceRedSeqDeletionOutcome
memory : SourceJointCallerMemory state layout
domain : SourceCallerGraphDomain state layout
different : layout.successors ≠ layout.predecessors
childField :
  readAttribute state.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
parentTyped : ∃ entries order, state.heap parentAddress = some (Object.dictionary entries order)
coverage : SourceCallerFixedVertexCoverage state layout
virtualLabel : graph.label none = 0
address : graph.dictionary = layout.successors
reads : GraphInputReads state.heap graph none successors
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
rootLabel : graph.label (some root) = 1
parentField : readAttribute state.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentAddress)
binding :
  readSubscript state.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (sourceNodeValue graph.label (some (C.jungle.parent target)))
actual :
  readSubscript state.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (Value.integer parent)
nonTree : C.jungle.parent target ≠ some source
run :
  SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) state after outcome
scope : SourceProtectedDeletionDomain state layout 1 (graph.label (some source)) (graph.label (some target)) outcome
⊢ SourceLnfClosureCapture
LNF/Reducible/SourceCallerSemanticDeletionScope.lean:74:144: error: unsolved goals
V : Type u
state after : OwnedHeap
capture : SourceLnfClosureCapture
layout : SourceRedSeqStateLayout
graph : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
C : Configuration V
root source target : V
parentAddress : Nat
parent : Int
outcome : SourceRedSeqDeletionOutcome
memory : SourceJointCallerMemory state layout
domain : SourceCallerGraphDomain state layout
different : layout.successors ≠ layout.predecessors
childField :
  readAttribute state.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
parentTyped : ∃ entries order, state.heap parentAddress = some (Object.dictionary entries order)
coverage : SourceCallerFixedVertexCoverage state layout
virtualLabel : graph.label none = 0
address : graph.dictionary = layout.successors
reads : GraphInputReads state.heap graph none successors
edges : ∀ (a b : V), C.edge a b → some b ∈ successors (some a)
onlyRoot : ∀ (node : V), C.jungle.parent node = none → node = root
rootLabel : graph.label (some root) = 1
parentField : readAttribute state.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentAddress)
binding :
  readSubscript state.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (sourceNodeValue graph.label (some (C.jungle.parent target)))
actual :
  readSubscript state.heap (Value.reference parentAddress) (Value.integer (graph.label (some target))) =
    some (Value.integer parent)
nonTree : C.jungle.parent target ≠ some source
run :
  SourceRedSeqDeletionRun layout capture 1 (graph.label (some source)) (graph.label (some target)) state after outcome
scope : SourceProtectedDeletionDomain state layout 1 (graph.label (some source)) (graph.label (some target)) outcome
⊢ ∃ childCell intervalCell,
    readAttribute after.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors) ∧
      readAttribute after.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentAddress) ∧
        (∃ entries order, after.heap parentAddress = some (Object.dictionary entries order)) ∧
          (∀ (node : Option V),
              readSubscript after.heap (Value.reference layout.dfs.successors) (Value.integer (graph.label node)) =
                some (Value.reference (childCell node))) ∧
            ∀ (node : Option V),
              readSubscript after.heap (Value.reference layout.intervals) (Value.integer (graph.label node)) =
                some (Value.reference (intervalCell node))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSemanticDeletionScope; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSemanticDeletionScope.log
