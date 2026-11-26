Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[435/435] Compile LNF.Reducible.SourceRebuildCursorProtection
LNF/Reducible/SourceRebuildCursorProtection.lean:129:26: error: don't know how to synthesize implicit argument `graph`
  @sourceRebuildTuplePush_history { heap := edgeHeap, owners := nodeAdded.owners } parentPushed ?m.237 ?m.238 ?m.239
    ?m.240 ?m.241 stack parent pre parentPush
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
nodeAdded parentPushed : OwnedHeap
edgeHeap : Heap
childCell : Nat
root : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap, owners := nodeAdded.owners } parentPushed
childPush : SourceRebuildTuplePushRun stack child Value.none parentPushed after
nodeOwner : nodeAdded.owners cursor = some (StorageRole.privateStorage 11)
nodeTyped : nodeAdded.heap cursor = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded
nodeStorage : MaintainedBackendStorage nodeAdded tree children intervals reverse graph
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nodeAdded.heap tree = before.heap tree
nodeField : readAttribute nodeAdded.heap (Value.reference tree) "succ" = some (Value.reference children)
edgeTyped : edgeHeap cursor = some (Object.array values)
edgeStorage :
  MaintainedBackendStorage { heap := edgeHeap, owners := nodeAdded.owners } tree children intervals reverse graph
nodeStack : nodeAdded.owners stack = some privateStackRole
parentOwner : parentPushed.owners cursor = some (StorageRole.privateStorage 11)
parentTyped : parentPushed.heap cursor = some (Object.array values)
⊢ Nat
LNF/Reducible/SourceRebuildCursorProtection.lean:129:26: error: don't know how to synthesize implicit argument `reverse`
  @sourceRebuildTuplePush_history { heap := edgeHeap, owners := nodeAdded.owners } parentPushed ?m.237 ?m.238 ?m.239
    ?m.240 ?m.241 stack parent pre parentPush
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
nodeAdded parentPushed : OwnedHeap
edgeHeap : Heap
childCell : Nat
root : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap, owners := nodeAdded.owners } parentPushed
childPush : SourceRebuildTuplePushRun stack child Value.none parentPushed after
nodeOwner : nodeAdded.owners cursor = some (StorageRole.privateStorage 11)
nodeTyped : nodeAdded.heap cursor = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded
nodeStorage : MaintainedBackendStorage nodeAdded tree children intervals reverse graph
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nodeAdded.heap tree = before.heap tree
nodeField : readAttribute nodeAdded.heap (Value.reference tree) "succ" = some (Value.reference children)
edgeTyped : edgeHeap cursor = some (Object.array values)
edgeStorage :
  MaintainedBackendStorage { heap := edgeHeap, owners := nodeAdded.owners } tree children intervals reverse graph
nodeStack : nodeAdded.owners stack = some privateStackRole
parentOwner : parentPushed.owners cursor = some (StorageRole.privateStorage 11)
parentTyped : parentPushed.heap cursor = some (Object.array values)
⊢ Nat
LNF/Reducible/SourceRebuildCursorProtection.lean:129:26: error: don't know how to synthesize implicit argument `intervals`
  @sourceRebuildTuplePush_history { heap := edgeHeap, owners := nodeAdded.owners } parentPushed ?m.237 ?m.238 ?m.239
    ?m.240 ?m.241 stack parent pre parentPush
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
nodeAdded parentPushed : OwnedHeap
edgeHeap : Heap
childCell : Nat
root : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap, owners := nodeAdded.owners } parentPushed
childPush : SourceRebuildTuplePushRun stack child Value.none parentPushed after
nodeOwner : nodeAdded.owners cursor = some (StorageRole.privateStorage 11)
nodeTyped : nodeAdded.heap cursor = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded
nodeStorage : MaintainedBackendStorage nodeAdded tree children intervals reverse graph
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nodeAdded.heap tree = before.heap tree
nodeField : readAttribute nodeAdded.heap (Value.reference tree) "succ" = some (Value.reference children)
edgeTyped : edgeHeap cursor = some (Object.array values)
edgeStorage :
  MaintainedBackendStorage { heap := edgeHeap, owners := nodeAdded.owners } tree children intervals reverse graph
nodeStack : nodeAdded.owners stack = some privateStackRole
parentOwner : parentPushed.owners cursor = some (StorageRole.privateStorage 11)
parentTyped : parentPushed.heap cursor = some (Object.array values)
⊢ Nat
LNF/Reducible/SourceRebuildCursorProtection.lean:129:26: error: don't know how to synthesize implicit argument `children`
  @sourceRebuildTuplePush_history { heap := edgeHeap, owners := nodeAdded.owners } parentPushed ?m.237 ?m.238 ?m.239
    ?m.240 ?m.241 stack parent pre parentPush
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
nodeAdded parentPushed : OwnedHeap
edgeHeap : Heap
childCell : Nat
root : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap, owners := nodeAdded.owners } parentPushed
childPush : SourceRebuildTuplePushRun stack child Value.none parentPushed after
nodeOwner : nodeAdded.owners cursor = some (StorageRole.privateStorage 11)
nodeTyped : nodeAdded.heap cursor = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded
nodeStorage : MaintainedBackendStorage nodeAdded tree children intervals reverse graph
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nodeAdded.heap tree = before.heap tree
nodeField : readAttribute nodeAdded.heap (Value.reference tree) "succ" = some (Value.reference children)
edgeTyped : edgeHeap cursor = some (Object.array values)
edgeStorage :
  MaintainedBackendStorage { heap := edgeHeap, owners := nodeAdded.owners } tree children intervals reverse graph
nodeStack : nodeAdded.owners stack = some privateStackRole
parentOwner : parentPushed.owners cursor = some (StorageRole.privateStorage 11)
parentTyped : parentPushed.heap cursor = some (Object.array values)
⊢ Nat
LNF/Reducible/SourceRebuildCursorProtection.lean:129:26: error: don't know how to synthesize implicit argument `tree`
  @sourceRebuildTuplePush_history { heap := edgeHeap, owners := nodeAdded.owners } parentPushed ?m.237 ?m.238 ?m.239
    ?m.240 ?m.241 stack parent pre parentPush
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
nodeAdded parentPushed : OwnedHeap
edgeHeap : Heap
childCell : Nat
root : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap, owners := nodeAdded.owners } parentPushed
childPush : SourceRebuildTuplePushRun stack child Value.none parentPushed after
nodeOwner : nodeAdded.owners cursor = some (StorageRole.privateStorage 11)
nodeTyped : nodeAdded.heap cursor = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded
nodeStorage : MaintainedBackendStorage nodeAdded tree children intervals reverse graph
attributes : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes attributes order)
frame : nodeAdded.heap tree = before.heap tree
nodeField : readAttribute nodeAdded.heap (Value.reference tree) "succ" = some (Value.reference children)
edgeTyped : edgeHeap cursor = some (Object.array values)
edgeStorage :
  MaintainedBackendStorage { heap := edgeHeap, owners := nodeAdded.owners } tree children intervals reverse graph
nodeStack : nodeAdded.owners stack = some privateStackRole
parentOwner : parentPushed.owners cursor = some (StorageRole.privateStorage 11)
parentTyped : parentPushed.heap cursor = some (Object.array values)
⊢ Nat
LNF/Reducible/SourceRebuildCursorProtection.lean:129:9: error: failed to infer `have` declaration type

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildCursorProtection; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildCursorProtection.log
