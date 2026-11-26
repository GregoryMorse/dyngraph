Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[182/183] Compile LNF.Reducible.SourceDfsSnapshotRelocatedRows
LNF/Reducible/SourceDfsSnapshotRelocatedRows.lean:91:4: error: Type mismatch: After simplification, term
  memory.events.reverseRead stamp
 has type
  (match before.heap (loopClockLayout layout).reverse with
    | some (Object.dictionary entries iterationOrder) => entries ↑stamp
    | some (Object.array entries) => if 0 ≤ ↑stamp then entries[(↑stamp).toNat]? else none
    | x => none) =
    encodedClockNode (loopClockLayout layout).label (clock.reverse stamp)
but is expected to have type
  data.reverse ↑stamp = encodedClockNode layout.children.label (clock.reverse stamp)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsSnapshotRelocatedRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsSnapshotRelocatedRows.log
