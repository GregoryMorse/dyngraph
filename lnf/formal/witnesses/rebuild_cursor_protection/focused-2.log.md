Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[435/435] Compile LNF.Reducible.SourceRebuildCursorProtection
LNF/Reducible/SourceRebuildCursorProtection.lean:118:88: error: Application type mismatch: The argument
  treeNode
has type
  Int
of sort `Type` but is expected to have type
  SourceDefaultTreeAddNodeRun tree children ?m.77 ?m.75 before ?m.69
of sort `Prop` in the application
  sourceTreeAddNode_privateCursor storage owned typed treeNode
LNF/Reducible/SourceRebuildCursorProtection.lean:119:58: error: Application type mismatch: The argument
  treeNode
has type
  Int
of sort `Type` but is expected to have type
  SourceDefaultTreeAddNodeRun tree children ?m.98 ?m.97 before ?m.91
of sort `Prop` in the application
  sourceTreeAddNode_history storage treeNode

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildCursorProtection; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildCursorProtection.log
