Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[387/387] Compile LNF.Reducible.SourceCallerDeletionKeyCoverage
LNF/Reducible/SourceCallerDeletionKeyCoverage.lean:76:30: error: Type mismatch
  dictionary
has type
  Value
but is expected to have type
  Nat
LNF/Reducible/SourceCallerDeletionKeyCoverage.lean:78:4: error: Tactic `subst` failed: did not find equation for eliminating 'parentValue'

case returned
before after : OwnedHeap
layout : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
source target parent : Int
dictionary : Value
data : DfsSnapshotPayload
memory : SourceJointCallerMemory before layout
childField :
  readAttribute before.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data
parentField : readAttribute before.heap (Value.reference layout.dfs.tree) "pred" = some dictionary
parentRead : readSubscript before.heap dictionary (Value.integer target) = some (Value.integer parent)
nonTree : parent ≠ source
coverage :
  ∀ (key : Int),
    (readSubscript before.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
      (readSubscript before.heap (Value.reference layout.intervals) (Value.integer key) ≠ none ↔
          key = 0 ∨ readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
        (readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔
          readSubscript before.heap (Value.reference layout.predecessors) (Value.integer key) ≠ none)
kind✝ : Value
moved✝ : Option Nat
snapshot✝ : Option DfsRestoreInputs
prepared✝ probed✝ : OwnedHeap
prepare :
  SourceCallerDeletionPrepareRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse source target
    before kind✝ moved✝ snapshot✝ prepared✝
dfsOperands :
  sourceCallerDfsOperands prepared✝.heap layout.dfsTuple = some (layout.dfs.tree, layout.intervals, layout.reverse)
probe :
  SourceDeletionWholeRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors
    layout.predecessors source target prepared✝ probed✝
lnfOperands :
  sourceLnfCallOperands probed✝.heap layout.lnf.tuple = some (layout.lnf.counts, layout.lnf.headers, layout.lnf.types)
callback :
  SourceLnfDeletionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target
    (decide (kind✝ = Value.integer 2)) (sourceLnfMovedArgument moved✝) probed✝ after
    SourceLnfDeletionOutcome.returnedNone
first :
  SourceJointCallerMemory prepared✝ layout ∧
    SnapshotPayloadFrame before prepared✝ ∧
      GraphPayloadFrame before prepared✝ ∧ prepared✝.heap layout.dfs.tree = before.heap layout.dfs.tree
objectFrame : ExistingObjectFrame before.heap prepared✝.heap
treeEntries : String → Option Value
treeOrder : List String
treeTyped : before.heap layout.dfs.tree = some (Object.attributes treeEntries treeOrder)
field :
  readAttribute prepared✝.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
parentField' : readAttribute prepared✝.heap (Value.reference layout.dfs.tree) "pred" = some dictionary
parentValue : Nat
parentReadField :
  readAttribute before.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentValue)
parentTyped : before.heap parentValue = some (Object.dictionary data.parents data.parentOrder)
same : sorry
⊢ ∀ (key : Int),
    (readSubscript after.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
      (readSubscript after.heap (Value.reference layout.intervals) (Value.integer key) ≠ none ↔
          key = 0 ∨ readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
        (readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔
          readSubscript after.heap (Value.reference layout.predecessors) (Value.integer key) ≠ none)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerDeletionKeyCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerDeletionKeyCoverage.log
