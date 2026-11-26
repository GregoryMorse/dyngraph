Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[362/362] Compile LNF.Reducible.SourceUfRejectGraphReceivers
LNF/Reducible/SourceUfRejectGraphReceivers.lean:143:31: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self succ pred : Nat
x y : Int
hadSucc hadPred : Bool
succField : readAttribute before.heap (Value.reference self) "succ" = some (Value.reference succ)
predField : readAttribute before.heap (Value.reference self) "pred" = some (Value.reference pred)
middle✝ : OwnedHeap
successor : SourceUfRejectDiscardRun succ x y hadSucc before middle✝
predecessor : SourceUfRejectDiscardRun pred y x hadPred middle✝ after
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectGraphReceivers; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectGraphReceivers.log
