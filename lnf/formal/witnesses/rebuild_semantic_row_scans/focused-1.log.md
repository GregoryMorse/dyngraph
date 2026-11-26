Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[457/457] Compile LNF.Reducible.SourceRebuildSemanticRowScans
LNF/Reducible/SourceRebuildSemanticRowScans.lean:63:51: error: Application type mismatch: The argument
  currentCursor
has type
  nextHeap cursor =
    some
      (Object.array
        [Value.reference (layout.cell (some node)), Value.integer (if some child = none then index else index + 1)])
but is expected to have type
  { heap := nextHeap, owners := before.owners }.heap cursor =
    some (Object.array [sourceRebuildSemanticReceiver layout allsources ?m.506, Value.integer ?m.508])
in the application
  sourceRebuildSemanticPendingRows_descend current currentPending currentSemantic owned currentCursor
LNF/Reducible/SourceRebuildSemanticRowScans.lean:130:51: error: Application type mismatch: The argument
  currentCursor
has type
  nextHeap cursor =
    some (Object.array [Value.reference allsources, Value.integer (if some child = none then index else index + 1)])
but is expected to have type
  { heap := nextHeap, owners := before.owners }.heap cursor =
    some (Object.array [sourceRebuildSemanticReceiver layout allsources ?m.515, Value.integer ?m.517])
in the application
  sourceRebuildSemanticPendingRows_descend current currentPending currentSemantic owned currentCursor

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticRowScans; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticRowScans.log
