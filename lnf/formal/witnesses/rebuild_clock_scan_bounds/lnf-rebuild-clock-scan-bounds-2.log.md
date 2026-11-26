Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[482/482] Compile LNF.Reducible.SourceRebuildClockScanBounds
LNF/Reducible/SourceRebuildClockScanBounds.lean:36:91: error: Expected type must not contain free variables
  StorageRole.intervalList candidate ≠ StorageRole.privateStorage 11

Hint: Use the `+revert` option to automatically clean up and revert free variables
LNF/Reducible/SourceRebuildClockScanBounds.lean:38:55: warning: This simp argument is unused:
  arraySet

Hint: Omit it from the simp argument list.
  [apply] simp [cursorTyped] at advance

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildClockScanBounds; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildClockScanBounds.log
