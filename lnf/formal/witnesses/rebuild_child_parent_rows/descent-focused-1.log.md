Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[474/474] Compile LNF.Reducible.SourceRebuildChildParentRows
LNF/Reducible/SourceRebuildChildParentRows.lean:65:8: error: `LNF.Reducible.DfsD3.sourceRebuildTuplePush_dictionaryFrame` has already been declared
LNF/Reducible/SourceRebuildChildParentRows.lean:102:91: error: Application type mismatch: The argument
  childTyped
has type
  { heap := edgeHeap, owners := nodeAdded.owners }.heap children = some (Object.dictionary childEntries childOrder)
but is expected to have type
  some (Object.dictionary childEntries childOrder) = some (Object.dictionary ?m.283 ?m.284)
in the application
  Eq.trans firstChildFrame childTyped

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildChildParentRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildChildParentRows.log
