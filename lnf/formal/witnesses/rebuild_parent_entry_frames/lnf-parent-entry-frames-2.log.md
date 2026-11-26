Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[527/527] Compile LNF.Reducible.SourceRebuildParentEntryFrames
LNF/Reducible/SourceRebuildParentEntryFrames.lean:79:8: error: Type mismatch: After simplification, term
  congrArg
    (fun object =>
      match object with
      | Object.array values => values[0]?
      | x => none)
    equal
 has type
  (match Object.array [Value.integer oldStart, newPost] with
    | Object.array values => values[0]?
    | x => none) =
    match Object.array [Value.integer start, post] with
    | Object.array values => values[0]?
    | x => none
but is expected to have type
  oldStart = start

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildParentEntryFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildParentEntryFrames.log
