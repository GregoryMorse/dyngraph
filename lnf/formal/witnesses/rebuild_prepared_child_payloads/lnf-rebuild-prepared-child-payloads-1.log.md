Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[489/489] Compile LNF.Reducible.SourceRebuildPreparedChildPayloads
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:29:33: error: don't know how to synthesize placeholder for argument `b`
context:
N : Type u
before : OwnedHeap
label : N → Int
root : N
receiver value : Value
domain : SourceRebuildChildPayloadLabelDomain before label root
address : Nat
node : Int
values : List Value
typed : before.heap address = some (Object.array values)
real : RealNodeValues label root values
address✝ : Nat
values✝ next✝ : List Value
actual : before.heap address✝ = some (Object.set values✝)
run : visitedInsert before.heap receiver value = some (replaceObject before.heap address✝ (Object.set next✝))
owned :
  { heap := replaceObject before.heap address✝ (Object.set next✝), owners := before.owners }.owners address =
    some (StorageRole.childList node)
⊢ Nat
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:104:61: error: Application type mismatch: The argument
  actualLookup
has type
  readSubscript before.heap (Value.reference clock.intervalAddress) (Value.integer node) = some afterHeap
but is expected to have type
  readSubscript before.heap (Value.reference intervals) (Value.integer ?m.90) = some ?m.91
in the application
  clock.cellsOwned ?m.90 ?m.91 actualLookup
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:105:8: error: Invalid rewrite argument: The pattern to be substituted is a metavariable (`?m.91`) in this equality
  ?m.91 = Value.reference address
LNF/Reducible/SourceRebuildPreparedChildPayloads.lean:115:47: error: Application type mismatch: The argument
  owned
has type
  before.owners stack = some (StorageRole.privateStorage 2)
but is expected to have type
  before.owners stack = some (StorageRole.privateStorage 22)
in the application
  privateStackPop_ownedTreeFrame owned

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPreparedChildPayloads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPreparedChildPayloads.log
