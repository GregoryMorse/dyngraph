Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[592/592] Compile LNF.Reducible.SourceRebuildScanOrderedBrackets
LNF/Reducible/SourceRebuildScanOrderedBrackets.lean:108:60: error: Application type mismatch: The argument
  initialized
has type
  SourceRebuildInitializedKeyRows rows previous
but is expected to have type
  ∀ (candidate : Int),
    SourceRebuildUnfinishedPost { heap := nextHeap, owners := before.owners }.heap intervals candidate →
      candidate = node ∨ ∃ row, row ∈ rows ∧ row.snd.fst = candidate
in the application
  ih current currentPending cursorOwned (sourceRebuildNativeNext_cursorContents cursorTyped next) currentField
    currentShape currentBrackets currentOpen initialized

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanOrderedBrackets; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanOrderedBrackets.log
