Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[491/491] Compile LNF.Reducible.SourceRebuildScopedScanPayloads
LNF/Reducible/SourceRebuildScopedScanPayloads.lean:35:7: error: unsolved goals
V : Type u
baseline : Heap
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
before after : OwnedHeap
tree children intervals reverse stack visited cursor localIndex : Nat
node : V
time finalTime : Int
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some false
descend :
  SourceRebuildDescendRun tree children stack (layout.label (some node)) child✝ (Value.reference cursor)
    { heap := nextHeap✝, owners := before✝.owners } after✝
index : Int
storage : MaintainedBackendStorage before✝ tree children intervals reverse layout.dictionary
domain : SourceRebuildScopedChildPayloadLabelDomain baseline before✝ layout.label none
reads : GraphInputReads before✝.heap layout none successors
stackOwned : before✝.owners stack = some (StorageRole.privateStorage 2)
owned : before✝.owners cursor = some (StorageRole.privateStorage 11)
typed : before✝.heap cursor = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
⊢ layout.cell (some node) = layout.cell (some ?m.135)
LNF/Reducible/SourceRebuildScopedScanPayloads.lean:71:18: error: failed to infer `have` declaration type

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScopedScanPayloads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScopedScanPayloads.log
