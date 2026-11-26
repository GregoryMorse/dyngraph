Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[416/416] Compile LNF.Reducible.SourceRebuildVisitedEvolution
LNF/Reducible/SourceRebuildVisitedEvolution.lean:21:26: error: Application type mismatch: The argument
  typed
has type
  heap visited = some (Object.set values)
but is expected to have type
  some (Object.set values) = some (Object.set values)
in the application
  And.intro typed
LNF/Reducible/SourceRebuildVisitedEvolution.lean:31:34: error: Application type mismatch: The argument
  typed
has type
  heap visited = some (Object.set values)
but is expected to have type
  some (Object.set values) = some (Object.set values)
in the application
  And.intro typed
LNF/Reducible/SourceRebuildVisitedEvolution.lean:78:70: error: Function expected at
  or_comm
but this term has type
  ?m.198 ∨ ?m.199 ↔ ?m.199 ∨ ?m.198

Note: Expected a function because this term is being applied to the argument
  _

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildVisitedEvolution; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildVisitedEvolution.log
