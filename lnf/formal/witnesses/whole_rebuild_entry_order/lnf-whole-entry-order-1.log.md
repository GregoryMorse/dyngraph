Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[538/538] Compile LNF.Reducible.SourceWholeRebuildEntryOrder
LNF/Reducible/SourceWholeRebuildEntryOrder.lean:13:28: error(lean.unknownIdentifier): Unknown identifier `sourceBackendSeed_nativeKeyRows`
LNF/Reducible/SourceWholeRebuildEntryOrder.lean:13:9: error: Tactic `rcases` failed: `x✝ : ?m.7` is not an inductive datatype
LNF/Reducible/SourceWholeRebuildEntryOrder.lean:66:6: error(lean.unknownIdentifier): Unknown identifier `sourceRebuildSeed_constructedKeys`
LNF/Reducible/SourceWholeRebuildEntryOrder.lean:65:11: error: Tactic `rcases` failed: `x✝ : ?m.68` is not an inductive datatype

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceWholeRebuildEntryOrder; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceWholeRebuildEntryOrder.log
