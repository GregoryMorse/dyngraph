Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[248/248] Compile LNF.Reducible.SourceUfForestReceiver
LNF/Reducible/SourceUfForestReceiver.lean:15:2: error: Type mismatch
  field
has type
  readAttribute heap (Value.reference self) "djs_forest" = some (Value.reference forest)
but is expected to have type
  some (Value.reference forest) = some (Value.reference forest)
LNF/Reducible/SourceUfForestReceiver.lean:23:13: error: Application type mismatch: The argument
  typed
has type
  heap address = some (Object.attributes entries✝ iterationOrder✝)
but is expected to have type
  some (Object.attributes entries✝ iterationOrder✝) = some (Object.attributes ?m.130 ?m.133)
in the application
  Exists.intro ?m.133 typed
LNF/Reducible/SourceUfForestReceiver.lean:19:72: error: unsolved goals
case some.attributes
heap : Heap
address : Nat
name : String
value : Value
entries✝ : String → Option Value
iterationOrder✝ : List String
typed : heap address = some (Object.attributes entries✝ iterationOrder✝)
read : entries✝ name = some value
⊢ ∃ entries order, some (Object.attributes entries✝ iterationOrder✝) = some (Object.attributes entries order)
LNF/Reducible/SourceUfForestReceiver.lean:72:4: error: Dependent elimination failed: Failed to solve equation
  snapshot.4 = Value.none

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfForestReceiver; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfForestReceiver.log
