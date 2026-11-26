Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[225/225] Compile LNF.Reducible.SourceUfMakeSetFrames
LNF/Reducible/SourceUfMakeSetFrames.lean:53:45: error: don't know how to synthesize placeholder for argument `heap`
context:
before : OwnedHeap
self address : Nat
key : Int
object : Object
typed : before.heap address = some object
notForest : sourceOfflineDsuForest before.heap self ≠ some address
item✝ forest✝ : Nat
made✝ : OwnedHeap
written✝ : Heap
beforeRead : sourceOfflineDsuForest before.heap self = some forest✝
absent : ∃ entries order, before.heap forest✝ = some (Object.dictionary entries order) ∧ entries key = none
makeItem : SourceOfflineDsuItemRun key item✝ before made✝
forestRead : sourceOfflineDsuForest made✝.heap self = some forest✝
write : dictionaryWrite made✝.heap (Value.reference forest✝) key (Value.reference item✝) = some written✝
frame : ExistingObjectFrame before.heap made✝.heap
original : Object
selfTyped : before.heap self = some original
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfMakeSetFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfMakeSetFrames.log
