Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[318/318] Compile LNF.Reducible.SourceDfsRetainedOwners
LNF/Reducible/SourceDfsRetainedOwners.lean:17:38: error: Application type mismatch: The argument
  current
has type
  MaintainedBackendStorage { heap := cleared✝, owners := before.owners } tree children intervals reverse graph
but is expected to have type
  MaintainedBackendStorage before ?m.61 ?m.62 ?m.63 ?m.64 ?m.65
in the application
  maintainedHistory_oldOwners current
LNF/Reducible/SourceDfsRetainedOwners.lean:17:77: error: Application type mismatch: The argument
  current
has type
  MaintainedBackendStorage { heap := cleared✝, owners := before.owners } tree children intervals reverse graph
but is expected to have type
  MaintainedBackendStorage before ?m.68 ?m.69 ?m.70 ?m.71 ?m.72
in the application
  snapshotComprehension_history current
LNF/Reducible/SourceDfsRetainedOwners.lean:27:38: error: Application type mismatch: The argument
  current
has type
  MaintainedBackendStorage { heap := cleared✝, owners := before.owners } tree children intervals reverse graph
but is expected to have type
  MaintainedBackendStorage before ?m.61 ?m.62 ?m.63 ?m.64 ?m.65
in the application
  maintainedHistory_oldOwners current
LNF/Reducible/SourceDfsRetainedOwners.lean:27:77: error: Application type mismatch: The argument
  current
has type
  MaintainedBackendStorage { heap := cleared✝, owners := before.owners } tree children intervals reverse graph
but is expected to have type
  MaintainedBackendStorage before ?m.68 ?m.69 ?m.70 ?m.71 ?m.72
in the application
  snapshotComprehension_history current

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsRetainedOwners; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsRetainedOwners.log
