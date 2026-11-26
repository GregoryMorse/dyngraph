Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[492/492] Compile LNF.Reducible.SourceRebuildScopedLoopPayloads
LNF/Reducible/SourceRebuildScopedLoopPayloads.lean:81:95: error: Application type mismatch: The argument
  typed
has type
  popped address = some (Object.array [sourceRebuildSemanticReceiver layout allsources active, Value.integer index])
but is expected to have type
  before.heap address = some (Object.array ?m.895)
in the application
  sourceRebuildPrepare_existingCursorFrame owned typed
LNF/Reducible/SourceRebuildScopedLoopPayloads.lean:103:24: error: Application type mismatch: The argument
  rootScan
has type
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none 0 preparedTime
    (Value.reference address) 0 prepared nextTime iterated
but is expected to have type
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack ?m.1072 none (layout.label none) ?m.1075
    (Value.reference address) ?m.1078 prepared ?m.1076 ?m.1080
in the application
  sourceRebuildRootScan_semanticPendingRows preparedStorage preparedReads preparedRootOwned preparedRoots real
    preparedPending preparedSemantic cursorOwned cursorTyped preparedField rootScan

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScopedLoopPayloads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScopedLoopPayloads.log
