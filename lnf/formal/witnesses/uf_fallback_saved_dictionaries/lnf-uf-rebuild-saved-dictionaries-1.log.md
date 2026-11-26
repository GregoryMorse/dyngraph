Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[533/533] Compile LNF.Reducible.SourceUfRebuildSavedDictionaries
LNF/Reducible/SourceUfRebuildSavedDictionaries.lean:127:17: error: failed to infer `have` declaration type
LNF/Reducible/SourceUfRebuildSavedDictionaries.lean:223:70: error(lean.invalidField): Invalid field `trans`: The environment does not contain `Function.trans`, so it is not possible to project the field `trans` from an expression
  ih (maintainedHistory_projection preparedStorage scans) (Eq.trans third (Eq.trans second (Eq.trans first typed)))
    iteratedOwned
of type
  after✝.owners address = some (StorageRole.privateStorage token) → after✝.heap address = iterated✝.heap address

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRebuildSavedDictionaries; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRebuildSavedDictionaries.log
