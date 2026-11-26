Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[566/567] Compile LNF.Reducible.SourceUfRestoreRuntimeTypes
LNF/Reducible/SourceUfRestoreRuntimeTypes.lean:41:13: error: Application type mismatch: The argument
  typed
has type
  heap target = some (Object.dictionary entries✝ iterationOrder✝)
but is expected to have type
  some (Object.dictionary entries✝ iterationOrder✝) = some (Object.dictionary ?m.133 ?m.136)
in the application
  Exists.intro ?m.136 typed
LNF/Reducible/SourceUfRestoreRuntimeTypes.lean:37:71: error: unsolved goals
case some.dictionary
heap after : Heap
target : Nat
entries✝ : Int → Option Value
iterationOrder✝ : List Int
typed : heap target = some (Object.dictionary entries✝ iterationOrder✝)
run : replaceObject heap target (Object.dictionary (fun x => none) []) = after
⊢ ∃ entries order, some (Object.dictionary entries✝ iterationOrder✝) = some (Object.dictionary entries order)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRestoreRuntimeTypes; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRestoreRuntimeTypes.log
