Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[607/607] Compile LNF.Reducible.SourceRebuildScanParentChain
LNF/Reducible/SourceRebuildScanParentChain.lean:49:6: error: Type mismatch: After simplification, term
  activeParent
 has type
  (match before.heap parents with
    | some (Object.dictionary entries iterationOrder) => entries node
    | some (Object.array entries) => if 0 ≤ node then entries[node.toNat]? else none
    | x => none) =
    some (sourceRebuildPendingParentFrom Value.none pendingRows)
but is expected to have type
  (match nextHeap parents with
    | some (Object.dictionary entries iterationOrder) => entries node
    | some (Object.array entries) => if 0 ≤ node then entries[node.toNat]? else none
    | x => none) =
    some (sourceRebuildPendingParentFrom Value.none pendingRows)
LNF/Reducible/SourceRebuildScanParentChain.lean:68:6: error: Type mismatch: After simplification, term
  activeParent
 has type
  (match before.heap parents with
    | some (Object.dictionary entries iterationOrder) => entries node
    | some (Object.array entries) => if 0 ≤ node then entries[node.toNat]? else none
    | x => none) =
    some (sourceRebuildPendingParentFrom Value.none pendingRows)
but is expected to have type
  (match nextHeap parents with
    | some (Object.dictionary entries iterationOrder) => entries node
    | some (Object.array entries) => if 0 ≤ node then entries[node.toNat]? else none
    | x => none) =
    some (sourceRebuildPendingParentFrom Value.none pendingRows)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanParentChain; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanParentChain.log
