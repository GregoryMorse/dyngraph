Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[442/442] Compile LNF.Reducible.SourceCallerSeedSnapshotReads
LNF/Reducible/SourceCallerSeedSnapshotReads.lean:54:65: error: Application type mismatch: The argument
  childRead
has type
  data.children (label node) = some childValues
but is expected to have type
  some childValues = some childValues
in the application
  And.intro childRead
LNF/Reducible/SourceCallerSeedSnapshotReads.lean:54:75: error: Application type mismatch: The argument
  intervalRead
has type
  data.intervals (label node) = some intervalValues
but is expected to have type
  some intervalValues = some intervalValues
in the application
  And.intro intervalRead

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSeedSnapshotReads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSeedSnapshotReads.log
