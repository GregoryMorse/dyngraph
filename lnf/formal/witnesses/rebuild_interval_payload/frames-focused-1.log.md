Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[466/466] Compile LNF.Reducible.SourceRebuildIntervalPayloadFrames
LNF/Reducible/SourceRebuildIntervalPayloadFrames.lean:75:51: error: Expected type must not contain free variables
  StorageRole.intervalList intervalNode ≠ StorageRole.rootChildren

Hint: Use the `+revert` option to automatically clean up and revert free variables
LNF/Reducible/SourceRebuildIntervalPayloadFrames.lean:81:53: error: Expected type must not contain free variables
  StorageRole.intervalList intervalNode ≠ StorageRole.rootChildren

Hint: Use the `+revert` option to automatically clean up and revert free variables
LNF/Reducible/SourceRebuildIntervalPayloadFrames.lean:103:136: error: Expected type must not contain free variables
  StorageRole.intervalList intervalNode ≠ privateStackRole

Hint: Use the `+revert` option to automatically clean up and revert free variables

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildIntervalPayloadFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildIntervalPayloadFrames.log
