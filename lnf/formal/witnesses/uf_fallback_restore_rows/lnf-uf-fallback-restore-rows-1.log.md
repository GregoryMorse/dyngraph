Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[566/567] Compile LNF.Reducible.SourceUfRestoreRuntimeTypes
LNF/Reducible/SourceUfRestoreRuntimeTypes.lean:45:8: error: Tactic `cases` failed: major premise type is not an inductive type
  ?m.126

Explanation: the `cases` tactic is for constructor-based reasoning as well as for applying custom cases principles with a 'using' clause or a registered '@[cases_eliminator]' theorem. The above type neither is an inductive type nor has a registered theorem.

case restore.restore.restore
before : OwnedHeap
target oldRows savedRows : Nat
rows : List UfSavedRow
middle✝ : OwnedHeap
cleared✝ after✝ : Heap
clear : dictionaryClear middle✝.heap (Value.reference target) = some cleared✝
update : dictionaryUpdate cleared✝ (Value.reference target) (Value.reference oldRows) = some after✝
entries✝ : Int → Option Value
order✝ : List Int
iteration : before.heap oldRows = some (Object.dictionary entries✝ order✝)
keys : List.map UfSavedRow.key rows = order✝
loop : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before middle✝
x✝ : ?m.126
typed : ?m.127 = x✝
⊢ ∃ entries order, before.heap target = some (Object.dictionary entries order)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRestoreRuntimeTypes; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRestoreRuntimeTypes.log
