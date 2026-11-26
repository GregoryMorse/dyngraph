Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[400/400] Compile LNF.Reducible.SourceCallerChronologicalGraphInput
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:85:110: error: Application type mismatch: The argument
  graphSourceRead
has type
  readSubscript before.heap (Value.reference layout.successors) (Value.integer (graph.label (some source))) =
    some (Value.reference (graph.cell (some source)))
but is expected to have type
  readSubscript before.heap (Value.reference layout.successors) (Value.integer source✝) =
    some (Value.reference (graph.cell (some source)))
in the application
  Eq.trans (Eq.symm sourceRead) graphSourceRead
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:89:8: error: Application type mismatch: The argument
  targetRead
has type
  readSubscript before.heap (Value.reference layout.predecessors) (Value.integer target✝) =
    some (Value.reference predecessor✝)
but is expected to have type
  readSubscript before.heap (Value.reference layout.predecessors) (Value.integer (graph.label (some target))) =
    some (Value.reference ?m.167)
in the application
  sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads memory different domain address reads targetRead
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:80:4: error: Alternative `done` has not been provided
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:80:4: error: Alternative `deletion` has not been provided
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:103:84: error: Application type mismatch: The argument
  scope
has type
  SourceProtectedDeletionDomain before layout 1 source✝ target✝ outcome✝
but is expected to have type
  SourceProtectedDeletionDomain before layout 1 (graph.label (some source)) (graph.label (some target)) outcome
in the application
  sourceRedSeqDeletionRun_protected_semanticGraphInputReads memory different domain address reads scope
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:100:4: error: Alternative `done` has not been provided
LNF/Reducible/SourceCallerChronologicalGraphInput.lean:100:4: error: Alternative `insertion` has not been provided

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerChronologicalGraphInput; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerChronologicalGraphInput.log
