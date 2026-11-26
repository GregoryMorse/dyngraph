Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[281/281] Compile LNF.Reducible.SourceRedSeqInsertionComputedLayout
LNF/Reducible/SourceRedSeqInsertionComputedLayout.lean:28:13: error: Application type mismatch: The argument
  storage.core.clock
has type
  Nonempty
    (TimestampStorage after.owners after.heap (Value.reference layout.intervals) (Value.reference layout.reverse))
of sort `Prop` but is expected to have type
  TimestampStorage after.owners after.heap (Value.reference (loopClockLayout layout).intervals)
    (Value.reference (loopClockLayout layout).reverse)
of sort `Type` in the application
  Nonempty.intro storage.core.clock
LNF/Reducible/SourceRedSeqInsertionComputedLayout.lean:58:4: error: Type mismatch: After simplification, term
  result.left
 has type
  CallerGraphStorage after
    (sourceLnfStateCapture caller.lnf
        {
          overlay :=
            { heads := capture.overlay.heads, committed := capture.overlay.committed, tuple := capture.overlay.tuple,
              effToken := capture.overlay.effToken, findToken := capture.overlay.findToken,
              collapseToken := capture.overlay.collapseToken, headers := capture.overlay.headers,
              intervals := caller.intervals },
          pred := caller.predecessors, tree := caller.dfs.tree }).tree
    caller.dfs.successors
    (sourceLnfStateCapture caller.lnf
          {
            overlay :=
              { heads := capture.overlay.heads, committed := capture.overlay.committed, tuple := capture.overlay.tuple,
                effToken := capture.overlay.effToken, findToken := capture.overlay.findToken,
                collapseToken := capture.overlay.collapseToken, headers := capture.overlay.headers,
                intervals := caller.intervals },
            pred := caller.predecessors, tree := caller.dfs.tree }).overlay.intervals
    caller.reverse caller.successors
    (sourceLnfStateCapture caller.lnf
        {
          overlay :=
            { heads := capture.overlay.heads, committed := capture.overlay.committed, tuple := capture.overlay.tuple,
              effToken := capture.overlay.effToken, findToken := capture.overlay.findToken,
              collapseToken := capture.overlay.collapseToken, headers := capture.overlay.headers,
              intervals := caller.intervals },
          pred := caller.predecessors, tree := caller.dfs.tree }).pred
but is expected to have type
  CallerGraphStorage after caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse caller.successors
    caller.predecessors

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqInsertionComputedLayout; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqInsertionComputedLayout.log
