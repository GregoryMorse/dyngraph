Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[471/471] Compile LNF.Reducible.SourceRebuildClockEntryBounds
LNF/Reducible/SourceRebuildClockEntryBounds.lean:50:44: error(lean.unknownIdentifier): Unknown identifier `lt_of_lt_of_le`
LNF/Reducible/SourceRebuildClockEntryBounds.lean:51:32: error(lean.unknownIdentifier): Unknown identifier `lt_of_lt_of_le`
LNF/Reducible/SourceRebuildClockEntryBounds.lean:57:4: error: type expected, got
  (SourceIntervalPayloadBelowShape after intervals : Int → Prop)
LNF/Reducible/SourceRebuildClockEntryBounds.lean:80:13: error: Function expected at
  SourceIntervalPayloadBelowShape before.heap intervals time
but this term has type
  Prop

Note: Expected a function because this term is being applied to the argument
  ceiling
LNF/Reducible/SourceRebuildClockEntryBounds.lean:82:37: error: Function expected at
  SourceIntervalPayloadBelowShape after.heap intervals (time + 1)
but this term has type
  Prop

Note: Expected a function because this term is being applied to the argument
  ceiling
LNF/Reducible/SourceRebuildClockEntryBounds.lean:134:25: error(lean.unknownIdentifier): Unknown identifier `shape_frame`
LNF/Reducible/SourceRebuildClockEntryBounds.lean:156:25: error: don't know how to synthesize implicit argument `ceiling`
  @sourceRebuildEnterClock_intervalPayloadBelow before entered✝ tree children intervals reverse graph visited node time
    ?m.88 storage shape clock
context:
before after : OwnedHeap
tree children intervals reverse graph allsources visited : Nat
order : Option Nat
node time : Int
pre prepared : Value
storage : MaintainedBackendStorage before tree children intervals reverse graph
shape : SourceIntervalPayloadBelowShape before.heap intervals time
entered✝ : OwnedHeap
pending : pre = Value.none
clock : SourceRebuildEnterClockRun intervals reverse visited node time before entered✝
iterator : SourceRebuildPreRun graph allsources order node entered✝ prepared after
⊢ Int

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildClockEntryBounds; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildClockEntryBounds.log
