Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[272/272] Compile LNF.Reducible.SourceCallerConstructorRowDomains
LNF/Reducible/SourceCallerConstructorRowDomains.lean:320:6: error: Tactic `subst` failed: did not find equation for eliminating 'intervals'

case root.initializeRun
before after : OwnedHeap
layout : TreeConstructorLayout
cell intervals reverse tuple : Nat
root : Int
live : StorageLive before
initialized✝ : OwnedHeap
childCell✝ intervalCell✝ : Nat
operands : sourceCallerDfsOperands initialized✝.heap tuple = some (layout.tree, intervals, reverse)
addRoot :
  SourceAddNodeDfsRun layout.tree layout.successors intervals reverse root childCell✝ intervalCell✝ initialized✝ after
core : BackendStorageCore initialized✝ layout.tree layout.successors intervals reverse
added :
  ∀ (key : Int),
    (readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔
        key = root ∨ readSubscript initialized✝.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
      (readSubscript after.heap (Value.reference intervals) (Value.integer key) ≠ none ↔
        key = root ∨ readSubscript initialized✝.heap (Value.reference intervals) (Value.integer key) ≠ none)
constructed✝ : OwnedHeap
seed : SourceInitDfsRun layout cell intervals reverse before constructed✝
returnTuple :
  allocateOwned constructed✝ tuple (StorageRole.privateStorage 34)
      (Object.array (sourceCallerDfsTuple layout.tree intervals reverse)) =
    some initialized✝
domain :
  ∀ (key : Int),
    (readSubscript constructed✝.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔ key = 0) ∧
      (readSubscript constructed✝.heap (Value.reference intervals) (Value.integer key) ≠ none ↔ key = 0)
original : BackendStorageCore constructed✝ layout.tree layout.successors intervals reverse
entries : Int → Option Value
order : List Int
reference : Value.reference layout.successors = Value.reference layout.successors
typed : constructed✝.heap layout.successors = some (Object.dictionary entries order)
owned : constructed✝.owners layout.successors = some StorageRole.childDictionary
childTyped : constructed✝.heap layout.successors = some (Object.dictionary entries order)
childFrame : initialized✝.heap layout.successors = constructed✝.heap layout.successors
clock : TimestampStorage constructed✝.owners constructed✝.heap (Value.reference intervals) (Value.reference reverse)
intervalTyped :
  constructed✝.heap clock.intervalAddress = some (Object.dictionary clock.intervalEntries clock.intervalOrder)
same : intervals = clock.intervalAddress
⊢ ∀ (key : Int),
    (readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔ key = 0 ∨ key = root) ∧
      (readSubscript after.heap (Value.reference intervals) (Value.integer key) ≠ none ↔ key = 0 ∨ key = root)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructorRowDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructorRowDomains.log
