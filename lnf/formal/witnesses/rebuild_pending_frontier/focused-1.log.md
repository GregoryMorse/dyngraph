Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[436/436] Compile LNF.Reducible.SourceRebuildPendingFrontier
LNF/Reducible/SourceRebuildPendingFrontier.lean:105:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  childTuple
in the target expression
  parentPushed.heap tuple✝ = none

case push
before : OwnedHeap
tree children intervals reverse graph stack : Nat
parent child : Int
pre : Value
values : List Value
storage : MaintainedBackendStorage before tree children intervals reverse graph
owned : before.owners stack = some privateStackRole
typed : before.heap stack = some (Object.array values)
childField : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
nodeAdded parentPushed : OwnedHeap
edgeHeap : Heap
childCell : Nat
root : Int
treeNode : SourceDefaultTreeAddNodeRun tree children child childCell before nodeAdded
treeEdge : SourceDefaultTreeAddEdgeRun nodeAdded.heap tree parent child root edgeHeap
parentPush : SourceRebuildTuplePushRun stack parent pre { heap := edgeHeap, owners := nodeAdded.owners } parentPushed
nodeOwner : nodeAdded.owners stack = some (StorageRole.privateStorage 2)
nodeTyped : nodeAdded.heap stack = some (Object.array values)
nodeHistory : MaintainedBackendHistory tree children intervals reverse graph before nodeAdded
nodeStorage : MaintainedBackendStorage nodeAdded tree children intervals reverse graph
entries : String → Option Value
order : List String
attributeTyped : before.heap tree = some (Object.attributes entries order)
frame : nodeAdded.heap tree = before.heap tree
nodeField : readAttribute nodeAdded.heap (Value.reference tree) "succ" = some (Value.reference children)
edgeTyped : edgeHeap stack = some (Object.array values)
parentTuple : Nat
parentSeparate : parentTuple ≠ stack
parentOwner : parentPushed.owners parentTuple = some (StorageRole.privateStorage 12)
parentTyped : parentPushed.heap parentTuple = some (Object.array [Value.integer parent, pre])
parentStack : parentPushed.heap stack = some (Object.array (values ++ [Value.reference parentTuple]))
childTuple : Nat
childSeparate : childTuple ≠ stack
allocated✝ : OwnedHeap
after✝ : Heap
tuple✝ : Nat
allocate :
  allocateOwned parentPushed tuple✝ (StorageRole.privateStorage 12) (Object.array [Value.integer child, Value.none]) =
    some allocated✝
append : arrayAppend allocated✝.heap (Value.reference stack) (Value.reference tuple✝) = some after✝
childOwner : { heap := after✝, owners := allocated✝.owners }.owners childTuple = some (StorageRole.privateStorage 12)
childTyped :
  { heap := after✝, owners := allocated✝.owners }.heap childTuple =
    some (Object.array [Value.integer child, Value.none])
childStack :
  { heap := after✝, owners := allocated✝.owners }.heap stack =
    some (Object.array (values ++ [Value.reference parentTuple] ++ [Value.reference childTuple]))
parentAfter :
  { heap := after✝, owners := allocated✝.owners }.heap parentTuple = some (Object.array [Value.integer parent, pre])
same : parentTuple = childTuple
fresh : parentPushed.heap tuple✝ = none
⊢ False
LNF/Reducible/SourceRebuildPendingFrontier.lean:108:9: error: Type mismatch: After simplification, term
  childStack
 has type
  @Eq (Option Object) (after.heap stack)
    (some (Object.array (values ++ ([Value.reference parentTuple] ++ [Value.reference childTuple]))))
but is expected to have type
  @Eq (Option Object) (after.heap stack)
    (some (Object.array (values ++ [Value.reference parentTuple, Value.reference childTuple])))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingFrontier; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingFrontier.log
