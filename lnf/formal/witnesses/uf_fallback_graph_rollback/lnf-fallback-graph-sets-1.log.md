Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[580/580] Compile LNF.Reducible.SourceUfFallbackGraphSets
LNF/Reducible/SourceUfFallbackGraphSets.lean:76:44: error: don't know how to synthesize placeholder for argument `after`
context:
before after : OwnedHeap
layout : TreeConstructorLayout
self graph sources allsources stack visited intervals reverse address : Nat
mode : Option Nat
values : List Value
live : StorageLive before
registry : GraphCellRegistry before graph
typed : before.heap address = some (Object.set values)
owned : before.owners address = some graphSuccessorRole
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
  SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited mode 1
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
first : arguments✝.heap address = before.heap address ∧ arguments✝.owners address = before.owners address
argumentsLive : StorageLive arguments✝
argumentsRegistry : GraphCellRegistry arguments✝ graph
constructedStorage : MaintainedBackendStorage constructed✝ layout.tree layout.successors intervals reverse graph
setupLive : StorageLive controls✝
⊢ OwnedHeap
LNF/Reducible/SourceUfFallbackGraphSets.lean:76:42: error: don't know how to synthesize placeholder for argument `before`
context:
before after : OwnedHeap
layout : TreeConstructorLayout
self graph sources allsources stack visited intervals reverse address : Nat
mode : Option Nat
values : List Value
live : StorageLive before
registry : GraphCellRegistry before graph
typed : before.heap address = some (Object.set values)
owned : before.owners address = some graphSuccessorRole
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
  SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited mode 1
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
first : arguments✝.heap address = before.heap address ∧ arguments✝.owners address = before.owners address
argumentsLive : StorageLive arguments✝
argumentsRegistry : GraphCellRegistry arguments✝ graph
constructedStorage : MaintainedBackendStorage constructed✝ layout.tree layout.successors intervals reverse graph
setupLive : StorageLive controls✝
⊢ OwnedHeap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackGraphSets; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackGraphSets.log
