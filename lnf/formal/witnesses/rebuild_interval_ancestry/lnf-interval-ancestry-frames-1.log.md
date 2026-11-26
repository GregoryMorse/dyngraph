Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[622/622] Compile LNF.Reducible.SourceRebuildIntervalAncestryFrames
LNF/Reducible/SourceRebuildIntervalAncestryFrames.lean:40:24: error: Type mismatch: After simplification, term
  edge
 has type
  (match before.heap parents with
    | some (Object.dictionary entries iterationOrder) => entries x✝
    | some (Object.array entries) => if 0 ≤ x✝ then entries[x✝.toNat]? else none
    | x => none) =
    some (Value.integer x✝¹)
but is expected to have type
  (match after parents with
    | some (Object.dictionary entries iterationOrder) => entries x✝
    | some (Object.array entries) => if 0 ≤ x✝ then entries[x✝.toNat]? else none
    | x => none) =
    some (Value.integer x✝¹)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildIntervalAncestryFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildIntervalAncestryFrames.log
