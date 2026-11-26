Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[526/526] Compile LNF.Reducible.SourceUfSweepDisjointSetSeed
LNF/Reducible/SourceUfSweepDisjointSetSeed.lean:21:30: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self forest : Nat
keys : List Int
key✝ : Int
rest✝ : List Int
item✝ forest✝ : Nat
before✝ made✝ after✝ : OwnedHeap
written✝ : Heap
item : SourceOfflineDsuItemRun key✝ item✝ before✝ made✝
forestRead : sourceOfflineDsuForest made✝.heap self = some forest✝
write : dictionaryWrite made✝.heap (Value.reference forest✝) key✝ (Value.reference item✝) = some written✝
tail : SourceOfflineDsuInitItemsRun self rest✝ { heap := written✝, owners := made✝.owners } after✝
ih :
  readAttribute { heap := written✝, owners := made✝.owners }.heap (Value.reference self) "djs_forest" =
      some (Value.reference forest) →
    readAttribute after✝.heap (Value.reference self) "djs_forest" = some (Value.reference forest)
field : readAttribute before✝.heap (Value.reference self) "djs_forest" = some (Value.reference forest)
entries : String → Option Value
order : List String
typed : before✝.heap self = some (Object.attributes entries order)
frame : made✝.heap self = before✝.heap self
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepDisjointSetSeed; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepDisjointSetSeed.log
