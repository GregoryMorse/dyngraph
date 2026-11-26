Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[463/464] Compile LNF.Reducible.SourceRebuildReverseDictionaryFrame
LNF/Reducible/SourceRebuildReverseDictionaryFrame.lean:91:61: error(lean.invalidField): Invalid field `reverseEntries`: The environment does not contain `LNF.Reducible.DfsD3.TimestampStorage.reverseEntries`, so it is not possible to project the field `reverseEntries` from an expression
  clock
of type
  TimestampStorage before.owners before.heap (Value.reference intervals) (Value.reference reverse)
LNF/Reducible/SourceRebuildReverseDictionaryFrame.lean:91:82: error(lean.invalidField): Invalid field `reverseOrder`: The environment does not contain `LNF.Reducible.DfsD3.TimestampStorage.reverseOrder`, so it is not possible to project the field `reverseOrder` from an expression
  clock
of type
  TimestampStorage before.owners before.heap (Value.reference intervals) (Value.reference reverse)
LNF/Reducible/SourceRebuildReverseDictionaryFrame.lean:92:37: error(lean.invalidField): Invalid field `reverseHeap`: The environment does not contain `LNF.Reducible.DfsD3.TimestampStorage.reverseHeap`, so it is not possible to project the field `reverseHeap` from an expression
  clock
of type
  TimestampStorage before.owners before.heap (Value.reference intervals) (Value.reference reverse)
LNF/Reducible/SourceRebuildReverseDictionaryFrame.lean:102:48: error: Application type mismatch: The argument
  first
has type
  nodeAdded✝.heap reverse = before.heap reverse
but is expected to have type
  nodeAdded✝.heap reverse = before.heap intervals
in the application
  Eq.trans second first

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildReverseDictionaryFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildReverseDictionaryFrame.log
