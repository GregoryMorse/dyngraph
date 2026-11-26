Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[438/438] Compile LNF.Reducible.SourceRebuildScanTupleFrame
LNF/Reducible/SourceRebuildScanTupleFrame.lean:113:38: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph stack visited cursor tuple : Nat
node time finalTime : Int
localIndex : Nat
receiver : Value
values : List Value
index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node time (Value.reference cursor)
    (index✝ + 1) { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  ∀ {cursorIndex : Int},
    MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
      { heap := nextHeap✝, owners := before✝.owners }.owners stack = some privateStackRole →
        { heap := nextHeap✝, owners := before✝.owners }.owners cursor = some (StorageRole.privateStorage 11) →
          { heap := nextHeap✝, owners := before✝.owners }.heap cursor =
              some (Object.array [receiver, Value.integer cursorIndex]) →
            { heap := nextHeap✝, owners := before✝.owners }.owners tuple = some (StorageRole.privateStorage 12) →
              { heap := nextHeap✝, owners := before✝.owners }.heap tuple = some (Object.array values) →
                readAttribute { heap := nextHeap✝, owners := before✝.owners }.heap (Value.reference tree) "succ" =
                    some (Value.reference children) →
                  after✝.owners tuple = some (StorageRole.privateStorage 12) ∧
                    after✝.heap tuple = some (Object.array values)
cursorIndex : Int
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
stackOwned : before✝.owners stack = some privateStackRole
cursorOwned : before✝.owners cursor = some (StorageRole.privateStorage 11)
cursorTyped : before✝.heap cursor = some (Object.array [receiver, Value.integer cursorIndex])
owned : before✝.owners tuple = some (StorageRole.privateStorage 12)
typed : before✝.heap tuple = some (Object.array values)
childField : readAttribute before✝.heap (Value.reference tree) "succ" = some (Value.reference children)
history :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := nextHeap✝, owners := before✝.owners }
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
currentTuple : nextHeap✝ tuple = some (Object.array values)
currentCursor :
  nextHeap✝ cursor =
    some (Object.array [receiver, Value.integer (if some child✝ = none then cursorIndex else cursorIndex + 1)])
attributes : String → Option Value
order : List String
attributeTyped : before✝.heap tree = some (Object.attributes attributes order)
frame : { heap := nextHeap✝, owners := before✝.owners }.heap tree = before✝.heap tree
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanTupleFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanTupleFrame.log
