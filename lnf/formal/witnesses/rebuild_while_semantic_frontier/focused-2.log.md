Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[459/459] Compile LNF.Reducible.SourceRebuildWhileSemanticFrontier
LNF/Reducible/SourceRebuildWhileSemanticFrontier.lean:86:107: error: Application type mismatch: The argument
  typed
has type
  popped address = some (Object.array [sourceRebuildSemanticReceiver layout allsources active, Value.integer index])
but is expected to have type
  before.heap address = some (Object.array [sourceRebuildSemanticReceiver ?m.810 ?m.818 ?m.822, Value.integer ?m.825])
in the application
  sourceRebuildPrepare_resumeActiveFrontier owned typed
LNF/Reducible/SourceRebuildWhileSemanticFrontier.lean:132:4: error: `dsimp` made no progress

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhileSemanticFrontier; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhileSemanticFrontier.log
