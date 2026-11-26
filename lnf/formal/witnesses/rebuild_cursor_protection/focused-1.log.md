Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[435/435] Compile LNF.Reducible.SourceRebuildCursorProtection
LNF/Reducible/SourceRebuildCursorProtection.lean:123:35: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph stack cursor : Nat
parent child : Int
pre : Value
values : List Value
storage : MaintainedBackendStorage before tree children intervals reverse graph
stackOwned : before.owners stack = some privateStackRole
owned : before.owners cursor = some (StorageRole.privateStorage 11)
typed : before.heap cursor = some (Object.array values)
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
nodeAdded✝ parentPushed✝ : OwnedHeap
edgeHeap✝ : Heap
childCell✝ : Nat
root✝ : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell✝ before nodeAdded✝
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded✝.heap tree parent child root✝ edgeHeap✝
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap✝, owners := nodeAdded✝.owners } parentPushed✝
childPush : SourceRebuildTuplePushRun stack child Value.none parentPushed✝ after
nodeOwner : nodeAdded✝.owners cursor = some (StorageRole.privateStorage 11)
nodeTyped : nodeAdded✝.heap cursor = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded✝
nodeStorage : MaintainedBackendStorage nodeAdded✝ tree children intervals reverse graph
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nodeAdded✝.heap tree = before.heap tree
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildCursorProtection; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildCursorProtection.log
