Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[436/436] Compile LNF.Reducible.SourceRebuildPendingFrontier
LNF/Reducible/SourceRebuildPendingFrontier.lean:116:11: error: Type mismatch: After simplification, term
  replaceObject_at allocated.heap stack
    (Object.array (values ++ [Value.reference parentTuple] ++ [Value.reference childTuple]))
 has type
  replaceObject allocated.heap stack
      (Object.array (values ++ [Value.reference parentTuple] ++ [Value.reference childTuple])) stack =
    some (Object.array (values ++ [Value.reference parentTuple] ++ [Value.reference childTuple]))
but is expected to have type
  replaceObject allocated.heap stack
      (Object.array (values ++ [Value.reference parentTuple, Value.reference childTuple])) stack =
    some (Object.array (values ++ [Value.reference parentTuple, Value.reference childTuple]))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingFrontier; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingFrontier.log
