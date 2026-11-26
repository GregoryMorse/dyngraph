Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[378/378] Compile LNF.Reducible.SourceDfsEntryDictionaryFrame
LNF/Reducible/SourceDfsEntryDictionaryFrame.lean:54:97: error: Application type mismatch: The argument
  storage
has type
  TimestampStorage (visitedLoopState before top.frame.node visited).storage.owners
    (visitedLoopState before top.frame.node visited).storage.heap (Value.reference (loopClockLayout layout).intervals)
    (Value.reference (loopClockLayout layout).reverse)
but is expected to have type
  TimestampStorage before.storage.owners before.storage.heap ?m.221 ?m.222
in the application
  optionalTimestamp_registryDictionaryFrame ?m.235 owned different storage

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsEntryDictionaryFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsEntryDictionaryFrame.log
