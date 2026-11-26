Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[467/467] Compile LNF.Reducible.SourceRebuildIntervalPayloadShape
LNF/Reducible/SourceRebuildIntervalPayloadShape.lean:32:46: warning: This simp argument is unused:
  arraySet

Hint: Omit it from the simp argument list.
  [apply] simp [targetTyped] at run

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildIntervalPayloadShape.lean:124:38: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree children intervals reverse graph stack visited : Nat
order : Option Nat
node time finalTime : Int
pre : Value
index index✝ : Nat
before✝ after✝ : OwnedHeap
nextHeap✝ : Heap
child✝ finalTime✝ : Int
next : SourceRebuildNextRun order pre index✝ before✝.heap (some child✝) nextHeap✝
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre (index✝ + 1)
    { heap := nextHeap✝, owners := before✝.owners } finalTime✝ after✝
ih :
  MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph →
    { heap := nextHeap✝, owners := before✝.owners }.owners stack = some privateStackRole →
      readAttribute { heap := nextHeap✝, owners := before✝.owners }.heap (Value.reference tree) "succ" =
          some (Value.reference children) →
        SourceIntervalPayloadShape { heap := nextHeap✝, owners := before✝.owners }.heap intervals →
          SourceIntervalPayloadShape after✝.heap intervals
storage : MaintainedBackendStorage before✝ tree children intervals reverse graph
stackOwned : before✝.owners stack = some privateStackRole
childField : readAttribute before✝.heap (Value.reference tree) "succ" = some (Value.reference children)
shape : SourceIntervalPayloadShape before✝.heap intervals
history :
  MaintainedBackendHistory tree children intervals reverse graph before✝ { heap := nextHeap✝, owners := before✝.owners }
current : MaintainedBackendStorage { heap := nextHeap✝, owners := before✝.owners } tree children intervals reverse graph
currentOwner : { heap := nextHeap✝, owners := before✝.owners }.owners stack = some privateStackRole
entries : String → Option Value
keys : List String
typed : before✝.heap tree = some (Object.attributes entries keys)
frame : { heap := nextHeap✝, owners := before✝.owners }.heap tree = before✝.heap tree
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildIntervalPayloadShape; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildIntervalPayloadShape.log
