Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[430/430] Compile LNF.Reducible.SourceCallerNonTreeDeletionHistory
LNF/Reducible/SourceCallerNonTreeDeletionHistory.lean:111:52: error(lean.unknownIdentifier): Unknown identifier `not_and_or`
LNF/Reducible/SourceCallerNonTreeDeletionHistory.lean:114:19: error: Application type mismatch: The argument
  different
has type
  a ≠ source ∨ b ≠ target
but is expected to have type
  ¬(a = source ∧ b = target)
in the application
  And.intro different
LNF/Reducible/SourceCallerNonTreeDeletionHistory.lean:116:16: error: Application type mismatch: The argument
  different
has type
  ¬(a = source ∧ b = target)
but is expected to have type
  a ≠ source ∨ b ≠ target
in the application
  And.intro different

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerNonTreeDeletionHistory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerNonTreeDeletionHistory.log
