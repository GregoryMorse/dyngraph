Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[489/489] Compile LNF.Reducible.SourceRebuildPreparedChildPayloads
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:119:16: error: don't know how to synthesize implicit argument `heap`
  @replaceOwned_roleFrame before.owners ?m.201 stack (StorageRole.privateStorage 2) ?m.204 owned
context:
N : Type u
before : OwnedHeap
label : N → Int
root : N
stack : Nat
domain : SourceRebuildChildPayloadLabelDomain before label root
owned : before.owners stack = some (StorageRole.privateStorage 2)
values : List Value
typed : before.heap stack = some (Object.array values)
head✝ : Value
tail✝ : List Value
reversed : values.reverse = head✝ :: tail✝
actual :
  arrayPopLast before.heap (Value.reference stack) =
    some (head✝, replaceObject before.heap stack (Object.array tail✝.reverse))
⊢ Heap
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:119:39: error: don't know how to synthesize placeholder for argument `object`
context:
N : Type u
before : OwnedHeap
label : N → Int
root : N
stack : Nat
domain : SourceRebuildChildPayloadLabelDomain before label root
owned : before.owners stack = some (StorageRole.privateStorage 2)
values : List Value
typed : before.heap stack = some (Object.array values)
head✝ : Value
tail✝ : List Value
reversed : values.reverse = head✝ :: tail✝
actual :
  arrayPopLast before.heap (Value.reference stack) =
    some (head✝, replaceObject before.heap stack (Object.array tail✝.reverse))
⊢ Object
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:119:7: error: failed to infer `have` declaration type
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:111:77: error: unsolved goals
case some.array.cons
N : Type u
before : OwnedHeap
label : N → Int
root : N
stack : Nat
domain : SourceRebuildChildPayloadLabelDomain before label root
owned : before.owners stack = some (StorageRole.privateStorage 2)
values : List Value
typed : before.heap stack = some (Object.array values)
head✝ : Value
tail✝ : List Value
reversed : values.reverse = head✝ :: tail✝
actual :
  arrayPopLast before.heap (Value.reference stack) =
    some (head✝, replaceObject before.heap stack (Object.array tail✝.reverse))
⊢ SourceRebuildChildPayloadLabelDomain
    { heap := replaceObject before.heap stack (Object.array tail✝.reverse), owners := before.owners } label root

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPreparedChildPayloads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPreparedChildPayloads.log
