Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[441/441] Compile LNF.Reducible.SourceRebuildPendingLoop
LNF/Reducible/SourceRebuildPendingLoop.lean:134:30: error(lean.unknownIdentifier): Unknown constant `List.length_eq_zero.mp`
LNF/Reducible/SourceRebuildPendingLoop.lean:153:34: error: Type mismatch: After simplification, term
  childField
 has type
  (match before✝.heap tree with
    | some (Object.attributes entries iterationOrder) => entries "succ"
    | x => none) =
    some (Value.reference children)
but is expected to have type
  (match popped✝ tree with
    | some (Object.attributes entries iterationOrder) => entries "succ"
    | x => none) =
    some (Value.reference children)
LNF/Reducible/SourceRebuildPendingLoop.lean:157:4: error: `dsimp` made no progress

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingLoop; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingLoop.log
