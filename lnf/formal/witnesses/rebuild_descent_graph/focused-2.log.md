Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[430/430] Compile LNF.Reducible.SourceRebuildDescentGraph
LNF/Reducible/SourceRebuildDescentGraph.lean:44:125: error: Application type mismatch: The argument
  parentRead
has type
  readAttribute h2 (Value.reference tree) "pred" = some dictionary
but is expected to have type
  readAttribute { heap := h2, owners := { heap := h1, owners := before.owners }.owners }.heap (Value.reference tree)
      "pred" =
    some (Value.reference ?m.206)
in the application
  treeFieldRegistry_readOwner current.core.fields ?m.218 parentRead

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildDescentGraph; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildDescentGraph.log
