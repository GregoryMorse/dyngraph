Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[387/387] Compile LNF.Reducible.SourceCallerDeletionKeyCoverage
LNF/Reducible/SourceCallerDeletionKeyCoverage.lean:104:50: error: don't know how to synthesize placeholder
context:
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
kind : Value
moved : Option Nat
snapshot : Option DfsRestoreInputs
prepared probed : OwnedHeap
prepare :
  SourceCallerDeletionPrepareRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse source target
    before kind moved snapshot prepared
dfsOperands :
  sourceCallerDfsOperands prepared.heap layout.dfsTuple = some (layout.dfs.tree, layout.intervals, layout.reverse)
probe :
  SourceDeletionWholeRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors
    layout.predecessors source target prepared probed
lnfOperands :
  sourceLnfCallOperands probed.heap layout.lnf.tuple = some (layout.lnf.counts, layout.lnf.headers, layout.lnf.types)
callback :
  SourceLnfDeletionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target
    (decide (kind = Value.integer 2)) (sourceLnfMovedArgument moved) probed after SourceLnfDeletionOutcome.returnedNone
first :
  SourceJointCallerMemory prepared layout ∧
    SnapshotPayloadFrame before prepared ∧
      GraphPayloadFrame before prepared ∧ prepared.heap layout.dfs.tree = before.heap layout.dfs.tree
objectFrame : ExistingObjectFrame before.heap prepared.heap
treeEntries : String → Option Value
treeOrder : List String
treeTyped : before.heap layout.dfs.tree = some (Object.attributes treeEntries treeOrder)
field :
  readAttribute prepared.heap (Value.reference layout.dfs.tree) "succ" = some (Value.reference layout.dfs.successors)
parentField' : readAttribute prepared.heap (Value.reference layout.dfs.tree) "pred" = some dictionary
parentAddress : Nat
parentReadField :
  readAttribute before.heap (Value.reference layout.dfs.tree) "pred" = some (Value.reference parentAddress)
parentHeap : before.heap parentAddress = some (Object.dictionary data.parents data.parentOrder)
parentReference : dictionary = Value.reference parentAddress
parentRead' : readSubscript prepared.heap dictionary (Value.integer target) = some (Value.integer parent)
rows :
  ∀ (key : Int),
    readSubscript probed.heap (Value.reference layout.dfs.successors) (Value.integer key) =
        readSubscript prepared.heap (Value.reference layout.dfs.successors) (Value.integer key) ∧
      readSubscript probed.heap (Value.reference layout.intervals) (Value.integer key) =
        readSubscript prepared.heap (Value.reference layout.intervals) (Value.integer key)
second :
  SourceJointCallerMemory probed layout ∧
    SnapshotPayloadFrame prepared probed ∧
      GraphPayloadFrame prepared probed ∧ probed.heap layout.dfs.tree = prepared.heap layout.dfs.tree
last : SourceLnfDeletionFrame probed after
entries : Int → Option Value
order : List Int
reference : Value.reference layout.dfs.successors = Value.reference layout.dfs.successors
childTyped : before.heap layout.dfs.successors = some (Object.dictionary entries order)
childOwner : before.owners layout.dfs.successors = some StorageRole.childDictionary
clock : TimestampStorage before.owners before.heap (Value.reference layout.intervals) (Value.reference layout.reverse)
intervalTyped : before.heap layout.intervals = some (Object.dictionary clock.intervalEntries clock.intervalOrder)
childFirst : prepared.heap layout.dfs.successors = before.heap layout.dfs.successors
intervalFirst : prepared.heap layout.intervals = before.heap layout.intervals
childLast : after.heap layout.dfs.successors = probed.heap layout.dfs.successors
lastClock :
  TimestampStorage probed.owners probed.heap (Value.reference layout.intervals) (Value.reference layout.reverse)
intervalOwner : probed.owners lastClock.intervalAddress = some StorageRole.intervalDictionary
intervalLast : after.heap lastClock.intervalAddress = probed.heap lastClock.intervalAddress
graph : GraphPayloadFrame before after
succFrame : after.heap layout.successors = before.heap layout.successors
predFrame : after.heap layout.predecessors = before.heap layout.predecessors
key : Int
childRead :
  readSubscript after.heap (Value.reference layout.dfs.successors) (Value.integer key) =
    readSubscript before.heap (Value.reference layout.dfs.successors) (Value.integer key)
intervalSame : layout.intervals = lastClock.intervalAddress
⊢ Option Object
LNF/Reducible/SourceCallerDeletionKeyCoverage.lean:106:4: error: Type mismatch: After simplification, term
  coverage key
 has type
  ((match before.heap layout.dfs.successors with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = 0 ∨
        (match before.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none) ∧
    ((match before.heap layout.intervals with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        key = 0 ∨
          (match before.heap layout.successors with
            | some (Object.dictionary entries iterationOrder) => entries key
            | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
            | x => none) ≠
            none) ∧
      ((match before.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        (match before.heap layout.predecessors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none)
but is expected to have type
  ((match after.heap layout.dfs.successors with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = 0 ∨
        (match before.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none) ∧
    ((match after.heap layout.intervals with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        key = 0 ∨
          (match before.heap layout.successors with
            | some (Object.dictionary entries iterationOrder) => entries key
            | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
            | x => none) ≠
            none) ∧
      ((match before.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        (match before.heap layout.predecessors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerDeletionKeyCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerDeletionKeyCoverage.log
