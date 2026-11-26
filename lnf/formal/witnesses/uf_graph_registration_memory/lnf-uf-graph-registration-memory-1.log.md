Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[299/299] Compile LNF.Reducible.SourceUfGraphRegistrationMemory
LNF/Reducible/SourceUfGraphRegistrationMemory.lean:49:8: error: `LNF.Reducible.DfsD3.sourceGraphCellStore_snapshotFrame` has already been declared
LNF/Reducible/SourceUfGraphRegistrationMemory.lean:73:84: error: Application type mismatch: The argument
  owned
has type
  before.owners dictionary = some graphDictionaryRole
but is expected to have type
  GraphCellRegistry before ?m.8
in the application
  sourceGraphCellStore_snapshotFrame live owned

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfGraphRegistrationMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfGraphRegistrationMemory.log
