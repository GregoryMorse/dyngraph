Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[341/341] Compile LNF.Reducible.SourceUfHelperNormalizedRows
LNF/Reducible/SourceUfHelperNormalizedRows.lean:153:23: error(lean.unknownIdentifier): Unknown identifier `outerValues`
LNF/Reducible/SourceUfHelperNormalizedRows.lean:154:23: error(lean.unknownIdentifier): Unknown identifier `outerValues`
LNF/Reducible/SourceUfHelperNormalizedRows.lean:155:23: error(lean.unknownIdentifier): Unknown identifier `outerValues`
LNF/Reducible/SourceUfHelperNormalizedRows.lean:156:23: error(lean.unknownIdentifier): Unknown identifier `outerValues`
LNF/Reducible/SourceUfHelperNormalizedRows.lean:157:23: error(lean.unknownIdentifier): Unknown identifier `outerValues`
LNF/Reducible/SourceUfHelperNormalizedRows.lean:158:23: error(lean.unknownIdentifier): Unknown identifier `outerValues`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfHelperNormalizedRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfHelperNormalizedRows.log
