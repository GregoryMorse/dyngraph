Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[580/581] Compile LNF.Reducible.SourceUfFallbackGraphSets
[581/581] Compile LNF.Reducible.SourceUfFallbackGraphRows
LNF/Reducible/SourceUfFallbackGraphRows.lean:85:28: error: Type mismatch: After simplification, term
  owned
 has type
  @Eq (Option StorageRole) (before.owners address) (some graphDictionaryRole)
but is expected to have type
  @Eq (Option StorageRole) (before.owners address) (some (StorageRole.privateStorage 5))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackGraphRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackGraphRows.log
