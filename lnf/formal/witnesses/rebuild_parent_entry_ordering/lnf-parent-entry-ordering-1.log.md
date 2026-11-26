Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[526/526] Compile LNF.Reducible.SourceRebuildParentEntryOrdering
LNF/Reducible/SourceRebuildParentEntryOrdering.lean:125:17: error: A placeholder `_` cannot be used where a function is expected
LNF/Reducible/SourceRebuildParentEntryOrdering.lean:169:61: error: Application type mismatch: The argument
  ownedReference
has type
  Value.reference parentCell = Value.reference ownedCell
but is expected to have type
  Value.reference ownedCell = Value.reference parentCell
in the application
  Value.reference.inj ownedReference

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildParentEntryOrdering; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildParentEntryOrdering.log
