Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[325/325] Compile LNF.Reducible.SourceUfDryCallForestDfsFields
LNF/Reducible/SourceUfDryCallForestDfsFields.lean:129:83: error(lean.invalidField): Invalid field `dfsResult`: The environment does not contain `LNF.Reducible.DfsD3.UfInsertionPayloadReads.dfsResult`, so it is not possible to project the field `dfsResult` from an expression
  reads
of type
  UfInsertionPayloadReads before.heap targets data
LNF/Reducible/SourceUfDryCallForestDfsFields.lean:82:21: warning: This simp argument is unused:
  OwnedHeap.mk.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfDryCallForestDfsFields.lean:82:41: warning: This simp argument is unused:
  true_and

Hint: Omit it from the simp argument list.
  [apply] simp_all only [OwnedHeap.mk.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryCallForestDfsFields; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryCallForestDfsFields.log
