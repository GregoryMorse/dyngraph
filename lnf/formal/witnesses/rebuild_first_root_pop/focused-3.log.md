Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[419/419] Compile LNF.Reducible.SourceRebuildFirstRootPop
LNF/Reducible/SourceRebuildFirstRootPop.lean:135:20: error: don't know how to synthesize placeholder
context:
before controls constructed after : OwnedHeap
layout : TreeConstructorLayout
sources graph allsources stack visited intervals reverse : Nat
sourceValues : List Value
entries : Int → Option Value
keys : List Int
finalTime : Int
live : StorageLive before
sourceTyped : before.heap sources = some (Object.array sourceValues)
dictionaryTyped : before.heap graph = some (Object.dictionary entries keys)
setup : SourceRebuildSetupRun sources graph allsources stack visited before controls
seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed
prepared✝ iterated✝ : OwnedHeap
popped✝ : Heap
tuple✝ nextPre✝ : Value
size✝ preparedTime✝ nextTime✝ : Int
notEmpty : size✝ ≠ 0
length : sourceArrayLength constructed.heap (Value.reference stack) = some (Value.integer size✝)
pop : arrayPopLast constructed.heap (Value.reference stack) = some (tuple✝, popped✝)
tail :
  SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none nextTime✝
    iterated✝ finalTime after
stackEmpty : popped✝ stack = some (Object.array [])
contents :
  popped✝ allsources =
    some
      (Object.array
        (sourceValues ++
          List.map Value.integer (List.filter (fun key => !decide (Value.integer key ∈ sourceValues)) keys)))
preRead : readSubscript popped✝ tuple✝ (Value.integer 1) = some Value.none
nodeRead : readSubscript popped✝ tuple✝ (Value.integer 0) = some (Value.integer 0)
scan :
  SourceRebuildScanRun layout.tree layout.successors intervals reverse graph stack visited none 0 preparedTime✝ nextPre✝
    0 prepared✝ nextTime✝ iterated✝
prepare :
  SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 1 Value.none
    { heap := popped✝, owners := constructed.owners } nextPre✝ preparedTime✝ prepared✝
clock : preparedTime✝ = 1 + 1
address : Nat
receiver : nextPre✝ = Value.reference address
cursorTyped : prepared✝.heap address = some (Object.array [Value.reference allsources, Value.integer 0])
rootTyped :
  prepared✝.heap allsources =
    some
      (Object.array
        (sourceValues ++
          List.map Value.integer (List.filter (fun key => !decide (Value.integer key ∈ sourceValues)) keys)))
⊢ Int

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildFirstRootPop; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildFirstRootPop.log
