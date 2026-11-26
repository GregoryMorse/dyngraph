Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[521/521] Compile LNF.Reducible.SourceUfRebuildDfsResult
LNF/Reducible/SourceUfRebuildDfsResult.lean:50:31: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
layout : TreeConstructorLayout
self graph sources allsources stack visited intervals reverse token : Nat
order : Option Nat
name : String
live : StorageLive before
registry : GraphCellRegistry before graph
owned : before.owners self = some (StorageRole.privateStorage token)
nonTree : name ≠ "dfs_tree"
nonIntervals : name ≠ "dfs_int"
nonReverse : name ≠ "dfs_revint"
arguments✝ controls✝ constructed✝ looped✝ returned✝ treeBound✝ intervalBound✝ : OwnedHeap
root✝ finalTime✝ : Int
tuple✝ : Nat
values✝ : List Value
treeValue✝ intervalValue✝ reverseValue✝ : Value
rootRead : readAttribute before.heap (Value.reference self) "root" = some (Value.integer root✝)
rootList :
  allocateOwned before sources (StorageRole.privateStorage 8) (Object.array [Value.integer root✝]) = some arguments✝
graphRead : readAttribute arguments✝.heap (Value.reference self) "succ" = some (Value.reference graph)
setup : SourceRebuildSetupRun sources graph allsources stack visited arguments✝ controls✝
seed : SourceBackendSeedRun layout 0 false false intervals reverse controls✝ constructed✝
loop :
  SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited order 1
    constructed✝ finalTime✝ looped✝
returnTuple :
  allocateOwned looped✝ tuple✝ (StorageRole.privateStorage 14)
      (Object.array [Value.reference layout.tree, Value.reference intervals, Value.reference reverse]) =
    some returned✝
unpack : SourceUfTupleUnpackRun 3 tuple✝ returned✝ values✝
treeLocal : values✝[0]? = some treeValue✝
intervalLocal : values✝[1]? = some intervalValue✝
reverseLocal : values✝[2]? = some reverseValue✝
treeWrite : ownedTreeAttributeAssign returned✝ self "dfs_tree" treeValue✝ = some treeBound✝
intervalWrite : ownedTreeAttributeAssign treeBound✝ self "dfs_int" intervalValue✝ = some intervalBound✝
reverseWrite : ownedTreeAttributeAssign intervalBound✝ self "dfs_revint" reverseValue✝ = some after
attrs : String → Option Value
attrOrder : List String
typed : before.heap self = some (Object.attributes attrs attrOrder)
allocationFrame : arguments✝.heap self = before.heap self ∧ arguments✝.owners self = before.owners self
dfs : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order arguments✝ returned✝
dfsFrame : returned✝.heap self = arguments✝.heap self ∧ returned✝.owners self = arguments✝.owners self
objectFrame : returned✝.heap self = before.heap self
⊢ Heap
LNF/Reducible/SourceUfRebuildDfsResult.lean:68:12: error(lean.unknownIdentifier): Unknown identifier `values`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRebuildDfsResult; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRebuildDfsResult.log
