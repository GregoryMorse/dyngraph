Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[293/293] Compile LNF.Reducible.SourceCallerRegistrationKeyCoverage
LNF/Reducible/SourceCallerRegistrationKeyCoverage.lean:40:15: error: Application type mismatch: The argument
  interval
has type
  after.heap clock.intervalAddress = before.heap clock.intervalAddress
but is expected to have type
  after.heap layout.intervals = before.heap layout.intervals
in the application
  ⟨child, interval⟩
LNF/Reducible/SourceCallerRegistrationKeyCoverage.lean:64:25: error: don't know how to synthesize placeholder
context:
before after : OwnedHeap
layout : SourceRedSeqStateLayout
node : Int
memory : SourceJointCallerMemory before layout
succState✝ predState✝ dfsState✝ : OwnedHeap
succCell✝ predCell✝ childCell✝ intervalCell✝ : Nat
succ : SourceGraphCellStoreRun layout.successors node succCell✝ [] before succState✝
pred : SourceGraphCellStoreRun layout.predecessors node predCell✝ [] succState✝ predState✝
operands :
  sourceCallerDfsOperands predState✝.heap layout.dfsTuple = some (layout.dfs.tree, layout.intervals, layout.reverse)
dfs :
  SourceAddNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node childCell✝
    intervalCell✝ predState✝ dfsState✝
lnf : SourceLnfAddNodeRun layout.lnf.tuple node dfsState✝ after
firstMemory : SourceJointCallerMemory succState✝ layout
secondMemory : SourceJointCallerMemory predState✝ layout
thirdMemory : SourceJointCallerMemory dfsState✝ layout
first :
  succState✝.heap layout.dfs.successors = before.heap layout.dfs.successors ∧
    succState✝.heap layout.intervals = before.heap layout.intervals
second :
  predState✝.heap layout.dfs.successors = succState✝.heap layout.dfs.successors ∧
    predState✝.heap layout.intervals = succState✝.heap layout.intervals
domain :
  ∀ (key : Int),
    (readSubscript dfsState✝.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none ↔
        key = node ∨ readSubscript predState✝.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none) ∧
      (readSubscript dfsState✝.heap (Value.reference layout.intervals) (Value.integer key) ≠ none ↔
        key = node ∨ readSubscript predState✝.heap (Value.reference layout.intervals) (Value.integer key) ≠ none)
tail : SourceLnfOutsideFrame dfsState✝ after
childTail : after.heap layout.dfs.successors = dfsState✝.heap layout.dfs.successors
clock :
  TimestampStorage dfsState✝.owners dfsState✝.heap (Value.reference layout.intervals) (Value.reference layout.reverse)
⊢ Option StorageRole
LNF/Reducible/SourceCallerRegistrationKeyCoverage.lean:95:30: error: Application type mismatch: The argument
  rfl
has type
  ?m.119 = ?m.119
but is expected to have type
  True
in the application
  Or.inl rfl
LNF/Reducible/SourceCallerRegistrationKeyCoverage.lean:95:54: error: Application type mismatch: The argument
  rfl
has type
  ?m.129 = ?m.129
but is expected to have type
  True
in the application
  Or.inl rfl
LNF/Reducible/SourceCallerRegistrationKeyCoverage.lean:98:30: error: Application type mismatch: The argument
  (coverage key).left
has type
  readSubscript before.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none ↔
    key = 0 ∨ readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none
but is expected to have type
  key = node ∨ readSubscript before.heap (Value.reference layout.dfs.successors) (Value.integer key) ≠ none ↔ ?m.153
in the application
  Iff.trans rows.left (coverage key).left
LNF/Reducible/SourceCallerRegistrationKeyCoverage.lean:99:33: error: Application type mismatch: The argument
  (coverage key).right.left
has type
  readSubscript before.heap (Value.reference layout.intervals) (Value.integer key) ≠ none ↔
    key = 0 ∨ readSubscript before.heap (Value.reference layout.successors) (Value.integer key) ≠ none
but is expected to have type
  key = node ∨ readSubscript before.heap (Value.reference layout.intervals) (Value.integer key) ≠ none ↔ ?m.162
in the application
  Iff.trans rows.right (coverage key).right.left

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRegistrationKeyCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRegistrationKeyCoverage.log
