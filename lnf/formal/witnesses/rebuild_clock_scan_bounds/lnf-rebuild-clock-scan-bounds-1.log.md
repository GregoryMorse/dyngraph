Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[482/482] Compile LNF.Reducible.SourceRebuildClockScanBounds
LNF/Reducible/SourceRebuildClockScanBounds.lean:36:67: error: Application type mismatch: The argument
  rfl
has type
  ?m.338 = ?m.338
but is expected to have type
  (StorageRole.intervalList candidate).isTree = true
in the application
  frame address (StorageRole.intervalList candidate) cellOwned rfl
LNF/Reducible/SourceRebuildClockScanBounds.lean:46:13: error: Function expected at
  SourceIntervalPayloadNonnegativeShape before.heap intervals
but this term has type
  Prop

Note: Expected a function because this term is being applied to the argument
  ceiling
LNF/Reducible/SourceRebuildClockScanBounds.lean:48:4: error: Function expected at
  SourceIntervalPayloadNonnegativeShape after.heap intervals
but this term has type
  Prop

Note: Expected a function because this term is being applied to the argument
  ceiling
LNF/Reducible/SourceRebuildClockScanBounds.lean:50:9: error(nested.lean.propRecLargeElim): Tactic `cases` failed with a nested error:
Tactic `induction` failed: recursor `Nonempty.casesOn` can only eliminate into `Prop`

before after : OwnedHeap
tree children intervals reverse graph stack : Nat
parent child ceiling : Int
pre : Value
storage : MaintainedBackendStorage before tree children intervals reverse graph
stackOwned : before.owners stack = some privateStackRole
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
shape : sorry
run : SourceRebuildDescendRun tree children stack parent child pre before after
dictionaryFrame : after.heap intervals = before.heap intervals
x✝ : Nonempty (TimestampStorage before.owners before.heap (Value.reference intervals) (Value.reference reverse))
⊢ sorry
LNF/Reducible/SourceRebuildClockScanBounds.lean:69:13: error: Function expected at
  SourceIntervalPayloadNonnegativeShape before.heap intervals
but this term has type
  Prop

Note: Expected a function because this term is being applied to the argument
  time
LNF/Reducible/SourceRebuildClockScanBounds.lean:71:52: error: Function expected at
  SourceIntervalPayloadNonnegativeShape after.heap intervals
but this term has type
  Prop

Note: Expected a function because this term is being applied to the argument
  finalTime

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildClockScanBounds; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildClockScanBounds.log
