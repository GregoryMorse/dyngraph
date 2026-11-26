Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[531/532] Compile LNF.Reducible.SourceRebuildParentVisited
LNF/Reducible/SourceRebuildParentVisited.lean:118:25: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.integer` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Expression.integer`
  [apply] `Value.integer`
LNF/Reducible/SourceRebuildParentVisited.lean:118:50: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.integer` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Expression.integer`
  [apply] `Value.integer`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildParentVisited; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildParentVisited.log
