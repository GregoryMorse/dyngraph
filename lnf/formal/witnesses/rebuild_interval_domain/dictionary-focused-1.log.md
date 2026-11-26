Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[463/463] Compile LNF.Reducible.SourceRebuildIntervalDictionaryFrames
LNF/Reducible/SourceRebuildIntervalDictionaryFrames.lean:43:60: error: Application type mismatch: The argument
  allocatedOwned
has type
  allocated.owners dictionary = before.owners dictionary
but is expected to have type
  before.owners ?m.88 = some ?m.90
in the application
  dictionaryWrite_other_owner_frame (childRegistry_dictionaryOwned storage.core.children) allocatedOwned
LNF/Reducible/SourceRebuildIntervalDictionaryFrames.lean:43:79: error: Expected type must not contain metavariables
  ?m.90 ≠ StorageRole.childDictionary

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildIntervalDictionaryFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildIntervalDictionaryFrames.log
