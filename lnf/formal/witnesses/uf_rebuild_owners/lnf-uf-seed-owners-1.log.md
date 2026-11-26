Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[529/529] Compile LNF.Reducible.SourceUfSeedOwners
LNF/Reducible/SourceUfSeedOwners.lean:37:90: error: Application type mismatch: The argument
  typeWrite
has type
  dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
but is expected to have type
  dictionaryWrite typeState✝.heap ?m.75 ?m.76 ?m.77 = some after✝
in the application
  dictionaryWrite_storageLive (dictionaryWrite_storageLive second.left ?m.85) typeWrite
LNF/Reducible/SourceUfSeedOwners.lean:37:77: error: Application type mismatch: The argument
  parentWrite
has type
  dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
but is expected to have type
  dictionaryWrite typeState✝.heap ?m.80 ?m.81 ?m.82 = some typeState✝.heap
in the application
  dictionaryWrite_storageLive second.left parentWrite

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSeedOwners; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSeedOwners.log
