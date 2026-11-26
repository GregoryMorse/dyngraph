Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[524/524] Compile LNF.Reducible.SourceUfRebuildSweepInputs
LNF/Reducible/SourceUfRebuildSweepInputs.lean:33:38: error: unsolved goals
before after : OwnedHeap
layout : TreeConstructorLayout
self graph predecessor sources allsources stack visited intervals reverse token : Nat
order : Option Nat
live : StorageLive before
registry : GraphCellRegistry before graph
predRegistry : GraphCellRegistry before predecessor
owned : before.owners self = some (StorageRole.privateStorage token)
predRead : readAttribute before.heap (Value.reference self) "pred" = some (Value.reference predecessor)
run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after
storage : MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph
afterOwned : after.owners self = some (StorageRole.privateStorage token)
afterPred : GraphCellRegistry after predecessor
treeRead : readAttribute after.heap (Value.reference self) "dfs_tree" = some (Value.reference layout.tree)
intervalRead : readAttribute after.heap (Value.reference self) "dfs_int" = some (Value.reference intervals)
reverseRead : readAttribute after.heap (Value.reference self) "dfs_revint" = some (Value.reference reverse)
afterPredRead : readAttribute after.heap (Value.reference self) "pred" = some (Value.reference predecessor)
⊢ (do
      let pred ← some (Value.reference predecessor)
      let tree ← some (Value.reference layout.tree)
      let intervals ← some (Value.reference intervals)
      let reverse ← some (Value.reference reverse)
      some (pred, tree, intervals, reverse)) =
    some (Value.reference predecessor, Value.reference layout.tree, Value.reference intervals, Value.reference reverse)
LNF/Reducible/SourceUfRebuildSweepInputs.lean:35:6: warning: This simp argument is unused:
  Option.bind_some

Hint: Omit it from the simp argument list.
  [apply] simp only [sourceUfSweepArguments, afterPredRead, treeRead, intervalRead, reverseRead, Option.pure_def]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRebuildSweepInputs; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRebuildSweepInputs.log
