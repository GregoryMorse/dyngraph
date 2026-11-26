Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[301/301] Compile LNF.Reducible.SourceUfAddNodeMemory
LNF/Reducible/SourceUfAddNodeMemory.lean:123:4: error: Too many variable names provided at alternative `assign`: 7 provided, but 6 expected
LNF/Reducible/SourceUfAddNodeMemory.lean:124:90: error: Application type mismatch: The argument
  parentWrite
has type
  readAttribute loopBefore (Value.reference self) "looptype" = some (Value.reference types)
but is expected to have type
  dictionaryWrite dfsState✝.heap ?m.396 ?m.397 ?m.398 = some ?m.395
in the application
  dictionaryWrite_storageLive s3.core.live parentWrite
LNF/Reducible/SourceUfAddNodeMemory.lean:124:103: error(lean.unknownIdentifier): Unknown identifier `typeWrite`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfAddNodeMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfAddNodeMemory.log
