Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[423/423] Compile LNF.Reducible.SourceRebuildChildPop
LNF/Reducible/SourceRebuildChildPop.lean:76:17: error: don't know how to synthesize placeholder
context:
before middle pushed after : OwnedHeap
tree children intervals reverse graph allsources stack visited : Nat
order : Option Nat
parent time finalTime : Int
pre : Value
empty : before.heap stack = some (Object.array [])
parentPush : SourceRebuildTuplePushRun stack parent pre before middle
prepared✝ iterated✝ : OwnedHeap
popped✝ : Heap
tuple✝ nextPre✝ : Value
size✝ node✝ preparedTime✝ nextTime✝ : Int
notEmpty : size✝ ≠ 0
nodeRead : readSubscript popped✝ tuple✝ (Value.integer 0) = some (Value.integer node✝)
scan :
  SourceRebuildScanRun tree children intervals reverse graph stack visited order node✝ preparedTime✝ nextPre✝ 0
    prepared✝ nextTime✝ iterated✝
length : sourceArrayLength pushed.heap (Value.reference stack) = some (Value.integer size✝)
pop : arrayPopLast pushed.heap (Value.reference stack) = some (tuple✝, popped✝)
tail :
  SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order nextTime✝ iterated✝
    finalTime after
parentTuple : Nat
parentRead : popped✝ parentTuple = some (Object.array [Value.integer parent, pre])
stackRead : popped✝ stack = some (Object.array [Value.reference parentTuple])
childPush : SourceRebuildTuplePushRun stack node✝ Value.none middle pushed
preRead : readSubscript popped✝ tuple✝ (Value.integer 1) = some Value.none
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited order node✝ time Value.none
    { heap := popped✝, owners := pushed.owners } nextPre✝ preparedTime✝ prepared✝
⊢ Int

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildChildPop; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildChildPop.log
