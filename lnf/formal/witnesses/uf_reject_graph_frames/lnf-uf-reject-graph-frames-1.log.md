Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[351/351] Compile LNF.Reducible.SourceUfRejectGraphFrames
LNF/Reducible/SourceUfRejectGraphFrames.lean:116:31: error: don't know how to synthesize placeholder for argument `b`
context:
layout : UfDryRunLayout
head : Int
seeds body address : Nat
before after : OwnedHeap
result : UfDryRunOutcome
values : List Value
typed : before.heap address = some (Object.set values)
work✝ : Nat
allocated✝ copied✝¹ : OwnedHeap
bodySet : allocateOwned before body (StorageRole.privateStorage 57) (Object.set []) = some allocated✝
loop : SourceUfDryLoopRun layout head body work✝ copied✝¹ after result
first : allocated✝.heap address = before.heap address ∧ allocated✝.owners address = before.owners address
notBody : address ≠ body
values✝ copied✝ : List Int
read : deletionSetInts allocated✝.heap (Value.reference seeds) = some values✝
unique : values✝.Nodup
enumeration : copied✝.Perm values✝
allocate :
  allocateOwned allocated✝ work✝ (StorageRole.privateStorage 57) (Object.set (List.map Value.integer copied✝)) =
    some copied✝¹
current : allocated✝.heap address = some (Object.set values)
second : copied✝¹.heap address = allocated✝.heap address ∧ copied✝¹.owners address = allocated✝.owners address
⊢ Nat

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectGraphFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectGraphFrames.log
