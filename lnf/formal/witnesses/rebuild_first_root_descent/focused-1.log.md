Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[421/421] Compile LNF.Reducible.SourceRebuildFirstRootDescent
LNF/Reducible/SourceRebuildFirstRootDescent.lean:70:32: error: don't know how to synthesize placeholder
context:
before after : OwnedHeap
tree children intervals reverse graph stack visited allsources address localIndex : Nat
time finalTime : Int
rest current : List Value
contents : before.heap allsources = some (Object.array (Value.integer 1 :: rest))
cursor : before.heap address = some (Object.array [Value.reference allsources, Value.integer 0])
visitedTyped : before.heap visited = some (Object.set current)
membership : ∀ (value : Value), value ∈ current ↔ value = Value.integer 0
absent : ¬Value.integer 1 ∈ current
nextHeap✝ : Heap
child✝ : Int
guard : nativeIntSetContains nextHeap✝ (Value.reference visited) child✝ = some true
next : SourceRebuildNextRun none (Value.reference address) localIndex before.heap (some child✝) nextHeap✝
tail :
  SourceRebuildScanRun tree children intervals reverse graph stack visited none 0 time (Value.reference address)
    (localIndex + 1) { heap := nextHeap✝, owners := before.owners } finalTime after
observation :
  0 ≤ 0 ∧
    match some child✝, next with
    | some node, run => (Value.integer 1 :: rest)[Int.toNat 0]? = some (Value.integer node)
    | none, run => (Value.integer 1 :: rest).length ≤ Int.toNat 0
⊢ Int

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildFirstRootDescent; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildFirstRootDescent.log
