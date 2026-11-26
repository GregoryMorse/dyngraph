Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[473/473] Compile LNF.Reducible.SourceCallerAcceptedNonAdoptingSnapshot
LNF/Reducible/SourceCallerAcceptedNonAdoptingSnapshot.lean:19:15: error: unsolved goals
case some
before after : OwnedHeap
tree children intervals reverse : Nat
storage : BackendStorageCore before tree children intervals reverse
frame : OwnedTreeFrame before after
key : Value
attributes :
  ∀ (name : String),
    readAttribute after.heap (Value.reference tree) name = readAttribute before.heap (Value.reference tree) name
address : Nat
owned : before.owners address = some StorageRole.parentDictionary
field : readAttribute before.heap (Value.reference tree) "pred" = some (Value.reference address)
same : after.heap address = before.heap address
⊢ (match Value.reference address, key with
    | Value.reference address, Value.integer index =>
      match after.heap address with
      | some (Object.dictionary entries iterationOrder) => entries index
      | some (Object.array entries) => if 0 ≤ index then entries[index.toNat]? else none
      | x => none
    | x, x_1 => none) =
    match Value.reference address, key with
    | Value.reference address, Value.integer index =>
      match before.heap address with
      | some (Object.dictionary entries iterationOrder) => entries index
      | some (Object.array entries) => if 0 ≤ index then entries[index.toNat]? else none
      | x => none
    | x, x_1 => none
LNF/Reducible/SourceCallerAcceptedNonAdoptingSnapshot.lean:23:62: warning: This simp argument is unused:
  same

Hint: Omit it from the simp argument list.
  [apply] simp [sourceTreeParentRead, attributes, field, readSubscript]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceCallerAcceptedNonAdoptingSnapshot.lean:79:12: error: Tactic `subst` failed: did not find equation for eliminating 'node'

case inr
before after : OwnedHeap
layout : SourceRedSeqStateLayout
capture : SourceLnfClosureCapture
source target : Int
data : DfsSnapshotPayload
memory : SourceJointCallerMemory before layout
sourcePresent : readSubscript before.heap (Value.reference layout.successors) (Value.integer source) ≠ none
targetPresent : readSubscript before.heap (Value.reference layout.successors) (Value.integer target) ≠ none
reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data
nonAdoption :
  sourceTreeParentRead after.heap (Value.reference layout.dfs.tree) (Value.integer target) ≠ some (Value.integer source)
registered✝ inserted✝ probed✝ : OwnedHeap
snapshot✝ : DfsRestoreInputs
data✝ : DfsSnapshotPayload
register : SourceCallerInsertionRegisterLoop layout [source, target] before registered✝
insert :
  SourceCallerEdgeRun NativeGraphSetMethod.add layout.successors layout.predecessors source target registered✝ inserted✝
savedReads : DfsSnapshotReads inserted✝.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data✝
probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot✝ inserted✝ probed✝ true
applyOperands :
  sourceLnfCallOperands probed✝.heap layout.lnf.tuple = some (layout.lnf.counts, layout.lnf.headers, layout.lnf.types)
apply :
  SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target true probed✝ after
    SourceLnfInsertionOutcome.returnedNone
node : Int
same : node = target ∨ node ∈ []
⊢ readSubscript before.heap (Value.reference layout.successors) (Value.integer node) ≠ none
LNF/Reducible/SourceCallerAcceptedNonAdoptingSnapshot.lean:76:54: warning: This simp argument is unused:
  List.mem_singleton

Hint: Omit it from the simp argument list.
  [apply] simp only [List.mem_cons] at member

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerAcceptedNonAdoptingSnapshot; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerAcceptedNonAdoptingSnapshot.log
