Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[607/607] Compile LNF.Reducible.SourceRebuildScanParentChain
LNF/Reducible/SourceRebuildScanParentChain.lean:45:65: error(lean.invalidField): Invalid field `heap`: The environment does not contain `Function.heap`, so it is not possible to project the field `heap` from an expression
  nextHeap
of type `Nat → Option Object`
LNF/Reducible/SourceRebuildScanParentChain.lean:47:48: error(lean.invalidField): Invalid field `heap`: The environment does not contain `Function.heap`, so it is not possible to project the field `heap` from an expression
  nextHeap
of type `Nat → Option Object`
LNF/Reducible/SourceRebuildScanParentChain.lean:64:65: error(lean.invalidField): Invalid field `heap`: The environment does not contain `Function.heap`, so it is not possible to project the field `heap` from an expression
  nextHeap
of type `Nat → Option Object`
LNF/Reducible/SourceRebuildScanParentChain.lean:66:48: error(lean.invalidField): Invalid field `heap`: The environment does not contain `Function.heap`, so it is not possible to project the field `heap` from an expression
  nextHeap
of type `Nat → Option Object`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanParentChain; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanParentChain.log
