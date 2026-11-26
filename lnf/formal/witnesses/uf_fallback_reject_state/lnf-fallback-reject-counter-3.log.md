Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[578/579] Compile LNF.Reducible.SourceUfFallbackCounterFrame
LNF/Reducible/SourceUfFallbackCounterFrame.lean:27:6: error: Application type mismatch: The argument
  Eq.trans dfsFrame.left allocationFrame.left
has type
  returned✝.heap self = before.heap self
but is expected to have type
  ?m.166 = ?m.167
in the application
  congrArg (fun heap => readAttribute heap (Value.reference self) name) (Eq.trans dfsFrame.left allocationFrame.left)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackCounterFrame; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackCounterFrame.log
