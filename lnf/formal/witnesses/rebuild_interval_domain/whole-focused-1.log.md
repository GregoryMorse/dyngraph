Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[465/465] Compile LNF.Reducible.SourceWholeRebuildIntervalDomain
LNF/Reducible/SourceWholeRebuildIntervalDomain.lean:21:53: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
treeLayout : TreeConstructorLayout
sources graph allsources stack visited intervals reverse : Nat
order : Option Nat
live : StorageLive before
registry : GraphCellRegistry before graph
controls✝ constructed✝ looped✝ : OwnedHeap
finalTime✝ : Int
returnedTuple✝ : Nat
setup : SourceRebuildSetupRun sources graph allsources stack visited before controls✝
seed : SourceBackendSeedRun treeLayout 0 false false intervals reverse controls✝ constructed✝
loop :
  SourceRebuildWhileRun treeLayout.tree treeLayout.successors intervals reverse graph allsources stack visited order 1
    constructed✝ finalTime✝ looped✝
returnTuple :
  allocateOwned looped✝ returnedTuple✝ (StorageRole.privateStorage 14)
      (Object.array [Value.reference treeLayout.tree, Value.reference intervals, Value.reference reverse]) =
    some after
storage : MaintainedBackendStorage constructed✝ treeLayout.tree treeLayout.successors intervals reverse graph
empty : constructed✝.heap visited = some (Object.set [])
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceWholeRebuildIntervalDomain; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceWholeRebuildIntervalDomain.log
