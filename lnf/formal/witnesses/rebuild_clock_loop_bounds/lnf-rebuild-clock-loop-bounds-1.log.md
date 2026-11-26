Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[484/484] Compile LNF.Reducible.SourceRebuildClockLoopBounds
LNF/Reducible/SourceRebuildClockLoopBounds.lean:60:39: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph allsources stack visited : Nat
time finalTime : Int
before✝ prepared✝ iterated✝ after✝ : OwnedHeap
popped✝ : Heap
tuple✝ pre✝ nextPre✝ : Value
size✝ node✝ time✝ preparedTime✝ nextTime✝ finalTime✝ : Int
length : sourceArrayLength before✝.heap (Value.reference stack) = some (Value.integer size✝)
notEmpty : size✝ ≠ 0
pop : arrayPopLast before✝.heap (Value.reference stack) = some (tuple✝, popped✝)
nodeRead : readSubscript popped✝ tuple✝ (Value.integer 0) = some (Value.integer node✝)
preRead : readSubscript popped✝ tuple✝ (Value.integer 1) = some pre✝
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none node✝ time✝ pre✝
    { heap := popped✝, owners := before✝.owners } nextPre✝ preparedTime✝ prepared✝
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime✝ iterated✝
    finalTime✝ after✝
ih :
  ∀ {rows : List RebuildPendingRow},
    MaintainedBackendStorage iterated✝ tree children intervals reverse graph →
      SourceRebuildPendingStack iterated✝ stack rows →
        readAttribute iterated✝.heap (Value.reference tree) "succ" = some (Value.reference children) →
          SourceIntervalPayloadBelowShape iterated✝.heap intervals nextTime✝ →
            SourceIntervalPayloadBelowShape after✝.heap intervals finalTime✝
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
pending : SourceRebuildPendingStack before✝ stack rows
childField : readAttribute before✝.heap (Value.reference tree) "succ" = some (Value.reference children)
shape : SourceIntervalPayloadBelowShape before✝.heap intervals time✝
priorRows : List RebuildPendingRow
tuple : Nat
decomposition : rows = priorRows ++ [(tuple, node✝, pre✝)]
valueEqual : tuple✝ = Value.reference tuple
poppedPending : SourceRebuildPendingStack { heap := popped✝, owners := before✝.owners } stack priorRows
poppedCursor : SourceRebuildPendingCursor { heap := popped✝, owners := before✝.owners } pre✝
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := popped✝, owners := before✝.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped✝, owners := before✝.owners } tree children intervals reverse graph
poppedShape : SourceIntervalPayloadBelowShape popped✝ intervals time✝
preparedShape : SourceIntervalPayloadBelowShape prepared✝.heap intervals preparedTime✝
prepareHistory :
  MaintainedBackendHistory tree children intervals reverse graph { heap := popped✝, owners := before✝.owners } prepared✝
preparedStorage : MaintainedBackendStorage prepared✝ tree children intervals reverse graph
preparedPending : SourceRebuildPendingStack prepared✝ stack priorRows
address : Nat
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node✝ preparedTime✝
    (Value.reference address) 0 prepared✝ nextTime✝ iterated✝
receiver : Value
index : Int
equal : nextPre✝ = Value.reference address
cursorOwned : prepared✝.owners address = some (StorageRole.privateStorage 11)
cursorTyped : prepared✝.heap address = some (Object.array [receiver, Value.integer index])
attributes : String → Option Value
order : List String
attributeTyped : before✝.heap tree = some (Object.attributes attributes order)
first : popped✝ tree = before✝.heap tree
second : prepared✝.heap tree = popped✝ tree
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildClockLoopBounds; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildClockLoopBounds.log
