Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[317/317] Compile LNF.Reducible.SourceUfDryCallStorage
LNF/Reducible/SourceUfDryCallStorage.lean:80:46: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
tree : Nat
before✝ after✝ : OwnedHeap
middle✝ : Heap
method✝ : NativeGraphSetMethod
receiver✝ : Value
value✝ : Int
run : SourceNativeGraphSetRun method✝ before✝.heap receiver✝ value✝ middle✝
tail : DryEffects { heap := middle✝, owners := before✝.owners } after✝
ih :
  StorageLive { heap := middle✝, owners := before✝.owners } →
    TreeFieldRegistry { heap := middle✝, owners := before✝.owners } tree →
      StorageLive after✝ ∧
        TreeFieldRegistry after✝ tree ∧
          ∀ (address : Nat) (role : StorageRole),
            { heap := middle✝, owners := before✝.owners }.owners address = some role → after✝.owners address = some role
live : StorageLive before✝
registry : TreeFieldRegistry before✝ tree
currentLive : StorageLive { heap := middle✝, owners := before✝.owners }
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDryCallStorage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDryCallStorage.log
