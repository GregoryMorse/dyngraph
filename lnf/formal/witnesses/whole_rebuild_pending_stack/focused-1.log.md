Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[442/442] Compile LNF.Reducible.SourceWholeRebuildPendingStack
LNF/Reducible/SourceWholeRebuildPendingStack.lean:43:36: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
layout : TreeConstructorLayout
sources graph allsources stack visited intervals reverse : Nat
live : StorageLive before
registry : GraphCellRegistry before graph
controls✝ constructed✝ looped✝ : OwnedHeap
finalTime✝ : Int
returnedTuple✝ : Nat
setup : SourceRebuildSetupRun sources graph allsources stack visited before controls✝
seed : SourceBackendSeedRun layout 0 false false intervals reverse controls✝ constructed✝
loop :
  SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none 1
    constructed✝ finalTime✝ looped✝
returnTuple :
  allocateOwned looped✝ returnedTuple✝ (StorageRole.privateStorage 14)
      (Object.array [Value.reference layout.tree, Value.reference intervals, Value.reference reverse]) =
    some after
storage : MaintainedBackendStorage constructed✝ layout.tree layout.successors intervals reverse graph
tuple : Nat
pending : SourceRebuildPendingStack constructed✝ stack [(tuple, 0, Value.none)]
attributeOrder : List String
attributes :
  constructed✝.heap layout.tree = some (Object.attributes (constructorAttributes layout 0 false false) attributeOrder)
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceWholeRebuildPendingStack; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceWholeRebuildPendingStack.log
