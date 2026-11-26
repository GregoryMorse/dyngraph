Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[441/441] Compile LNF.Reducible.SourceRebuildScanConstructedKeys
LNF/Reducible/SourceRebuildScanConstructedKeys.lean:117:27: error: don't know how to synthesize placeholder for argument `value`
context:
before after : OwnedHeap
tree children intervals reverse graph parents roots stack token visited : Nat
root node time finalTime : Int
order : Option Nat
pre : Value
index : Nat
previous : List Value
childData : Int → Option (List Value)
parentData : Int → Option Value
childOrder parentOrder : List Int
rootValues nodeValues rootsValues : List Value
sameKeys : SnapshotSameChildParentKeys childData parentData
rootVisited : Value.integer root ∈ previous
keys : SourceRebuildConstructedKeys childData root previous none
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some false
descend :
  SourceRebuildDescendRun tree children stack node child✝ pre { heap := nextHeap✝, owners := before✝.owners } after✝
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
rows :
  SourceRebuildRowContents before✝ tree children parents roots root node childData parentData childOrder parentOrder
    rootValues nodeValues rootsValues
stackOwned : before✝.owners stack = some (StorageRole.privateStorage token)
cursorOwned :
  order = none →
    ∀ (address : Nat), pre = Value.reference address → before✝.owners address = some (StorageRole.privateStorage 11)
visitedTyped : before✝.heap visited = some (Object.set previous)
treeFrame : OwnedTreeFrame before✝ { heap := nextHeap✝, owners := before✝.owners }
setFrame : SetObjectFrame before✝.heap nextHeap✝
nextStorage :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
nextRows :
  SourceRebuildRowContents { heap := nextHeap✝, owners := before✝.owners } tree children parents roots root node
    childData parentData childOrder parentOrder rootValues nodeValues rootsValues
nextVisited : nextHeap✝ visited = some (Object.set previous)
⊢ Int

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanConstructedKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanConstructedKeys.log
