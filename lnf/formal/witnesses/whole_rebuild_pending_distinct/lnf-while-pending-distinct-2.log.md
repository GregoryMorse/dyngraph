Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[460/461] Compile LNF.Reducible.SourceRebuildPendingRowsIdentity
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:14:27: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:14:27: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp at encoded

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
[461/461] Compile LNF.Reducible.SourceRebuildWhilePendingDistinct
LNF/Reducible/SourceRebuildWhilePendingDistinct.lean:65:24: error: don't know how to synthesize implicit argument `guard`
  @SourceRebuildWhilePendingDistinctHistory.done tree children intervals reverse graph allsources stack visited time✝
    state✝ pendingRows ?m.69 pending unique
context:
before after : OwnedHeap
tree children intervals reverse graph parents roots allsources stack visited : Nat
root time finalTime time✝ : Int
state✝ : OwnedHeap
guard : sourceArrayLength state✝.heap (Value.reference stack) = some (Value.integer 0)
previous : List Value
pendingRows : List RebuildPendingRow
pendingNode : Option Int
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
storage : MaintainedBackendStorage state✝ tree children intervals reverse graph
header : SourceRebuildNativeHeader state✝ tree children parents roots root
view : SnapshotDictionaryLists state✝.heap children childData childOrder
parentTyped : state✝.heap parents = some (Object.dictionary parentData parentOrder)
sameKeys : SnapshotSameChildParentKeys childData parentData
pending : SourceRebuildPendingStack state✝ stack pendingRows
unique : SourceRebuildPendingDistinct pendingRows
keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode
visitedOwned : state✝.owners visited = some (StorageRole.privateStorage 3)
visitedTyped : state✝.heap visited = some (Object.set previous)
keys : SourceRebuildConstructedKeys childData root previous pendingNode
rootReady : Value.integer root ∈ previous ∨ pendingNode = some root
⊢ sourceArrayLength state✝.heap (Value.reference stack) = some (Value.integer 0)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhilePendingDistinct; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhilePendingDistinct.log
