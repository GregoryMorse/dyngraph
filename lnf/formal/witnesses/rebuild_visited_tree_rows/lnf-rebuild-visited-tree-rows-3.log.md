Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[478/478] Compile LNF.Reducible.SourceRebuildVisitedTreeRows
LNF/Reducible/SourceRebuildVisitedTreeRows.lean:145:59: error: don't know how to synthesize placeholder for argument `heap`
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
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none node✝ preparedTime✝ nextPre✝ 0 prepared✝
    nextTime✝ iterated✝
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none nextTime✝ iterated✝
    finalTime✝ after✝
ih :
  ∀ {previous : List Value} {rows : List RebuildPendingRow},
    MaintainedBackendStorage iterated✝ tree children intervals reverse graph →
      iterated✝.heap visited = some (Object.set previous) →
        SourceRebuildVisitedTreeRowDomain iterated✝.heap tree children visited →
          SourceRebuildPendingStack iterated✝ stack rows →
            SourceRebuildPendingTreeRowDomain iterated✝.heap tree children rows →
              readAttribute iterated✝.heap (Value.reference tree) "succ" = some (Value.reference children) →
                SourceRebuildVisitedTreeRowDomain after✝.heap tree children visited
previous : List Value
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
typed : before✝.heap visited = some (Object.set previous)
visitedDomain : SourceRebuildVisitedTreeRowDomain before✝.heap tree children visited
pending : SourceRebuildPendingStack before✝ stack rows
pendingDomain : SourceRebuildPendingTreeRowDomain before✝.heap tree children rows
childField : readAttribute before✝.heap (Value.reference tree) "succ" = some (Value.reference children)
priorRows : List RebuildPendingRow
tuple : Nat
decomposition : rows = priorRows ++ [(tuple, node✝, pre✝)]
valueEqual : tuple✝ = Value.reference tuple
poppedPending : SourceRebuildPendingStack { heap := popped✝, owners := before✝.owners } stack priorRows
poppedCursor : SourceRebuildPendingCursor { heap := popped✝, owners := before✝.owners } pre✝
mutation : ArrayMutation before✝.heap popped✝
poppedHistory :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := popped✝, owners := before✝.owners }
poppedStorage :
  MaintainedBackendStorage { heap := popped✝, owners := before✝.owners } tree children intervals reverse graph
setFrame : popped✝ visited = before✝.heap visited
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildVisitedTreeRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildVisitedTreeRows.log
