Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[358/358] Compile LNF.Reducible.SourceUfRejectReturn
LNF/Reducible/SourceUfRejectReturn.lean:46:73: error: don't know how to synthesize placeholder
context:
before after : OwnedHeap
self : Nat
error : Bool
count✝ : Int
read : readAttribute before.heap (Value.reference self) "rejected_ops" = some (Value.integer count✝)
increment : ownedTreeAttributeAssign before self "rejected_ops" (Value.integer (count✝ + 1)) = some after
attrs : String → Option Value
order : List String
typed : before.heap self = some (Object.attributes attrs order)
actual :
  treeAttributeAssign before.heap (Value.reference self) "rejected_ops" (Value.integer (count✝ + 1)) = some after.heap
current : String
⊢ Int

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectReturn; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectReturn.log
