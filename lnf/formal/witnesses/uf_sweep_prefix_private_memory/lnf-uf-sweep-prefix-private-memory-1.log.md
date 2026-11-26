Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[529/529] Compile LNF.Reducible.SourceUfSweepSeedDsuPrivateMemory
LNF/Reducible/SourceUfSweepSeedDsuPrivateMemory.lean:37:54: error: Application type mismatch: The argument
  third
has type
  SourceOfflinePrivateMemory origin { heap := parentZero✝, owners := typeState✝.owners }
but is expected to have type
  SourceOfflinePrivateMemory origin typeState✝
in the application
  sourceOfflinePrivateMemory_dictionaryWrite third
LNF/Reducible/SourceUfSweepSeedDsuPrivateMemory.lean:37:83: error: Tactic `assumption` failed

origin before : OwnedHeap
pred parents types : Nat
memory : SourceOfflinePrivateMemory origin before
parentState✝ typeState✝ : OwnedHeap
parentZero✝ after✝ : Heap
parent : SourceUfConstantDictionaryRun pred parents 0 (Value.integer 0) before parentState✝
type : SourceUfConstantDictionaryRun pred types 0 (Value.integer 0) parentState✝ typeState✝
parentWrite : dictionaryWrite typeState✝.heap (Value.reference parents) 0 (Value.integer 0) = some parentZero✝
typeWrite : dictionaryWrite parentZero✝ (Value.reference types) 0 (Value.integer 0) = some after✝
first : SourceOfflinePrivateMemory origin parentState✝ ∧ origin.heap parents = none
second : SourceOfflinePrivateMemory origin typeState✝ ∧ origin.heap types = none
third : SourceOfflinePrivateMemory origin { heap := parentZero✝, owners := typeState✝.owners }
⊢ sourceOfflineValueFresh origin.heap ?m.90

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepSeedDsuPrivateMemory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepSeedDsuPrivateMemory.log
