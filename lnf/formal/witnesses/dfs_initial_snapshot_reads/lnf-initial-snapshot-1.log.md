Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[261/261] Compile LNF.Reducible.SourceDfsInitialSnapshotReads
LNF/Reducible/SourceDfsInitialSnapshotReads.lean:66:5: error: unexpected token 'initialize'; expected '_' or identifier
LNF/Reducible/SourceDfsInitialSnapshotReads.lean:66:15: error: unexpected token ':'; expected '{', identifier or term
LNF/Reducible/SourceDfsInitialSnapshotReads.lean:71:75: error: unexpected token ')'; expected '{', identifier or term

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsInitialSnapshotReads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsInitialSnapshotReads.log
