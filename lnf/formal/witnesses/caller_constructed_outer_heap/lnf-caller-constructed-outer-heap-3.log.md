Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[545/545] Compile LNF.Reducible.SourceCallerConstructedOuterHeap
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:51:66: error: Application type mismatch: The argument
  rfl
has type
  ?m.334 = ?m.334
but is expected to have type
  True
in the application
  ⟨True.intro, rfl⟩
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:55:55: error: Application type mismatch: The argument
  rfl
has type
  ?m.374 = ?m.374
but is expected to have type
  True
in the application
  ⟨True.intro, rfl⟩

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructedOuterHeap; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructedOuterHeap.log
