Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[488/488] Compile LNF.Reducible.SourceRebuildChildPayloadLabels
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:36:88: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:38:53: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:97:87: error(lean.invalidField): Invalid field `owners`: The environment does not contain `Function.owners`, so it is not possible to project the field `owners` from an expression
  allocated
of type
  ∀ (address : Nat) (node : Int),
    allocated✝.owners address = some (StorageRole.childList node) →
      ∃ values, allocated✝.heap address = some (Object.array values) ∧ RealNodeValues label root values
LNF/Reducible/SourceRebuildChildPayloadLabels.lean:129:8: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [owners, fresh] at owned

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildChildPayloadLabels; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildChildPayloadLabels.log
