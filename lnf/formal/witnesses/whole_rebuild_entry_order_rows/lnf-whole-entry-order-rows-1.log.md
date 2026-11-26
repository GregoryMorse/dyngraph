Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[588/589] Compile LNF.Reducible.SourceRebuildWhileEntryOrderRows
LNF/Reducible/SourceRebuildWhileEntryOrderRows.lean:137:98: error: Application type mismatch: The argument
  afterActive
has type
  SourceRebuildActiveEntryAfter prepared.heap intervals distinctPrior node
but is expected to have type
  SourceRebuildActiveEntryAfter prepared.heap intervals preparedRows ?m.950
in the application
  sourceRebuildScan_pendingEntryOrder preparedStorage preparedPending cursorOwned cursorTyped scanRows.successorField
    preparedShape preparedOrder afterActive
LNF/Reducible/SourceRebuildWhileEntryOrderRows.lean:157:74: error: Application type mismatch: The argument
  afterActive
has type
  SourceRebuildActiveEntryAfter prepared.heap intervals distinctPrior node
but is expected to have type
  SourceRebuildActiveEntryAfter prepared.heap intervals preparedRows node
in the application
  SourceRebuildWhilePendingEntryOrderHistory.step pending unique ordered preparedPending preparedUnique preparedOrder
    afterActive

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhileEntryOrderRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhileEntryOrderRows.log
