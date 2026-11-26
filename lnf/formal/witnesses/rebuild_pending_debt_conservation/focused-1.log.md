Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[450/450] Compile LNF.Reducible.SourceRebuildPendingDebtConservation
LNF/Reducible/SourceRebuildPendingDebtConservation.lean:134:80: error: don't know how to synthesize placeholder for argument `right`
context:
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse stack visited cursor allsources : Nat
node : V
time finalTime : Int
localIndex✝ : Nat
before✝ after✝ : OwnedHeap
previous rootValues : List Value
localIndex : Nat
before after : OwnedHeap
nextHeap : Heap
next : SourceRebuildNextRun none (Value.reference cursor) localIndex before.heap none nextHeap
clock :
  SourceRebuildExitClockRun intervals reverse (layout.label (some node)) time
    { heap := nextHeap, owners := before.owners } after
index : Int
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary
reads : GraphInputReads before.heap layout none successors
rootOwned : before.owners allsources = some (StorageRole.privateStorage 8)
roots : before.heap allsources = some (Object.array rootValues)
pending : SourceRebuildPendingStack before stack rows
owned : before.owners cursor = some (StorageRole.privateStorage 11)
typed : before.heap cursor = some (Object.array [Value.reference (layout.cell (some node)), Value.integer index])
visitedTyped : before.heap visited = some (Object.set previous)
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
history :
  MaintainedBackendHistory tree children intervals reverse layout.dictionary before
    { heap := nextHeap, owners := before.owners }
current :
  MaintainedBackendStorage { heap := nextHeap, owners := before.owners } tree children intervals reverse
    layout.dictionary
currentPending : SourceRebuildPendingStack { heap := nextHeap, owners := before.owners } stack rows
⊢ ∀ (row : RebuildPendingRow),
    row ∈ rows →
      ∀ (candidate : Int),
        SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
          SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate
LNF/Reducible/SourceRebuildPendingDebtConservation.lean:222:88: error: Application type mismatch: The argument
  afterTyped
has type
  after.heap cursor = some (Object.array [Value.reference (layout.cell (some node)), Value.integer remainingIndex])
but is expected to have type
  after.heap cursor = some (Object.array [sourceRebuildSemanticReceiver layout allsources ?m.354, Value.integer ?m.355])
in the application
  cursorDebt afterOwned afterTyped

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingDebtConservation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingDebtConservation.log
