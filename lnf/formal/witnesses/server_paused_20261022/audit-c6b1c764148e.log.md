Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[1663/1666] Compile LNF
LNF.lean:1:0: error: import LNF.Reducible.SourceUfForeignHelperReferences failed, environment already contains 'LNF.Reducible.DfsD3.sourceUfInsertionRestore_dfsReferences' from LNF.Reducible.SourceUfHelperReferences

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 209, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/check.py", line 98, in main
    run([lake,"build"])
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 196, in protected_run
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/verify/lnf/formal/.lake/lean435_remote/LNF.log
