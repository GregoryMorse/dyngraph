Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[442/442] Compile LNF.Reducible.SourceWholeRebuildPendingStack
LNF/Reducible/SourceWholeRebuildPendingStack.lean:46:54: error(lean.invalidField): Invalid field `live`: The environment does not contain `LNF.Reducible.DfsD3.MaintainedBackendStorage.live`, so it is not possible to project the field `live` from an expression
  loopStorage
of type
  MaintainedBackendStorage looped✝ layout.tree layout.successors intervals reverse graph

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceWholeRebuildPendingStack; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceWholeRebuildPendingStack.log
