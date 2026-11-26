Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[455/455] Compile LNF.Reducible.SourceRebuildWhileConstructedKeys
LNF/Reducible/SourceRebuildWhileConstructedKeys.lean:60:37: error(lean.unknownIdentifier): Unknown constant `List.length_eq_zero.mp`
LNF/Reducible/SourceRebuildWhileConstructedKeys.lean:107:49: error: Application type mismatch: The argument
  Eq.trans (Eq.symm pendingEq) debt
has type
  (if pre = Value.none then some node else none) = some root
but is expected to have type
  some ?m.676 = some ?m.677
in the application
  Option.some.inj (Eq.trans (Eq.symm pendingEq) debt)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhileConstructedKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhileConstructedKeys.log
