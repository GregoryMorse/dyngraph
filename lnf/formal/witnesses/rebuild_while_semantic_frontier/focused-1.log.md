Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[459/459] Compile LNF.Reducible.SourceRebuildWhileSemanticFrontier
LNF/Reducible/SourceRebuildWhileSemanticFrontier.lean:60:8: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  (tupleAddress, node, pre).snd.fst
in the target expression
  SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared

case step
V : Type u
layout : GraphSourceLayout (Option V)
successors : Option V → List (Option V)
tree children intervals reverse allsources stack visited : Nat
time✝ finalTime✝ : Int
before✝ after✝ : OwnedHeap
rootValues : List Value
virtualLabel : layout.label none = 0
real : ∀ (value : Value), value ∈ rootValues → ∃ node, value = Value.integer (layout.label (some node))
before prepared iterated after : OwnedHeap
popped : Heap
tuple pre nextPre : Value
size node time preparedTime nextTime finalTime : Int
length : sourceArrayLength before.heap (Value.reference stack) = some (Value.integer size)
notEmpty : size ≠ 0
pop : arrayPopLast before.heap (Value.reference stack) = some (tuple, popped)
nodeRead : readSubscript popped tuple (Value.integer 0) = some (Value.integer node)
preRead : readSubscript popped tuple (Value.integer 1) = some pre
prepare :
  SourceRebuildPrepareRun intervals reverse layout.dictionary allsources visited none node time pre
    { heap := popped, owners := before.owners } nextPre preparedTime prepared
scan :
  SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none node preparedTime nextPre 0
    prepared nextTime iterated
tail :
  SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none nextTime
    iterated finalTime after
ih :
  ∀ {previous : List Value} {rows : List RebuildPendingRow},
    MaintainedBackendStorage iterated tree children intervals reverse layout.dictionary →
      GraphInputReads iterated.heap layout none successors →
        iterated.owners allsources = some (StorageRole.privateStorage 8) →
          iterated.heap allsources = some (Object.array rootValues) →
            iterated.owners visited = some privateVisitedRole →
              iterated.heap visited = some (Object.set previous) →
                SourceRebuildPendingStack iterated stack rows →
                  SourceRebuildSemanticPendingRows iterated layout allsources rows →
                    SourceRebuildSemanticFrontier iterated layout successors rootValues allsources visited rows →
                      readAttribute iterated.heap (Value.reference tree) "succ" = some (Value.reference children) →
                        SourceRebuildSemanticFrontier after layout successors rootValues allsources visited []
previous : List Value
rows : List RebuildPendingRow
storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary
reads : GraphInputReads before.heap layout none successors
rootOwned : before.owners allsources = some (StorageRole.privateStorage 8)
roots : before.heap allsources = some (Object.array rootValues)
visitedOwned : before.owners visited = some privateVisitedRole
visitedTyped : before.heap visited = some (Object.set previous)
pending : SourceRebuildPendingStack before stack rows
semantic : SourceRebuildSemanticPendingRows before layout allsources rows
frontier : SourceRebuildSemanticFrontier before layout successors rootValues allsources visited rows
field : readAttribute before.heap (Value.reference tree) "succ" = some (Value.reference children)
priorRows : List RebuildPendingRow
tupleAddress : Nat
decomposition : rows = priorRows ++ [(tupleAddress, node, pre)]
tupleEqual : tuple = Value.reference tupleAddress
poppedPending : SourceRebuildPendingStack { heap := popped, owners := before.owners } stack priorRows
poppedSemantic :
  SourceRebuildSemanticPendingRows { heap := popped, owners := before.owners } layout allsources priorRows
mutation : ArrayMutation before.heap popped
poppedStorage :
  MaintainedBackendStorage { heap := popped, owners := before.owners } tree children intervals reverse layout.dictionary
poppedReads : GraphInputReads popped layout none successors
poppedVisited : popped visited = some (Object.set previous)
rootSeparate : allsources ≠ stack
poppedRoots : popped allsources = some (Object.array rootValues)
poppedFrontier :
  SourceRebuildSemanticFrontier { heap := popped, owners := before.owners } layout successors rootValues allsources
    visited (priorRows ++ [(tupleAddress, node, pre)])
active : Option V
label : (tupleAddress, node, pre).snd.fst = layout.label active
shape :
  (tupleAddress, node, pre).snd.snd = Value.none ∨
    ∃ address index,
      (tupleAddress, node, pre).snd.snd = Value.reference address ∧
        { heap := popped, owners := before.owners }.owners address = some (StorageRole.privateStorage 11) ∧
          { heap := popped, owners := before.owners }.heap address =
            some (Object.array [sourceRebuildSemanticReceiver layout allsources active, Value.integer index])
⊢ SourceRebuildSemanticFrontier after layout successors rootValues allsources visited []

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhileSemanticFrontier; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhileSemanticFrontier.log
