Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[467/467] Compile LNF.Reducible.SourceRebuildIntervalPayloadShape
LNF/Reducible/SourceRebuildIntervalPayloadShape.lean:32:46: warning: This simp argument is unused:
  arraySet

Hint: Omit it from the simp argument list.
  [apply] simp [targetTyped] at run

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildIntervalPayloadShape.lean:125:9: error: Type mismatch: After simplification, term
  childField
 has type
  (match before.heap tree with
    | some (Object.attributes entries iterationOrder) => entries "succ"
    | x => none) =
    some (Value.reference children)
but is expected to have type
  (match nextHeap tree with
    | some (Object.attributes entries iterationOrder) => entries "succ"
    | x => none) =
    some (Value.reference children)
LNF/Reducible/SourceRebuildIntervalPayloadShape.lean:135:9: error: Type mismatch: After simplification, term
  childField
 has type
  (match before.heap tree with
    | some (Object.attributes entries iterationOrder) => entries "succ"
    | x => none) =
    some (Value.reference children)
but is expected to have type
  (match nextHeap tree with
    | some (Object.attributes entries iterationOrder) => entries "succ"
    | x => none) =
    some (Value.reference children)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildIntervalPayloadShape; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildIntervalPayloadShape.log
