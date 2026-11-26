Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[389/389] Compile LNF.Reducible.SourceCallerNativeParentIncidence
LNF/Reducible/SourceCallerNativeParentIncidence.lean:31:18: error: Application type mismatch: The argument
  domain.paired (graph.label (some node))
has type
  sourceGraphKeyContains state.heap layout.successors (graph.label (some node)) =
    sourceGraphKeyContains state.heap layout.predecessors (graph.label (some node))
but is expected to have type
  (sourceGraphKeyContains state.heap layout.successors (graph.label (some node)) = some true) = ?m.109
in the application
  Eq.mp (domain.paired (graph.label (some node)))
LNF/Reducible/SourceCallerNativeParentIncidence.lean:45:4: error: Type mismatch: After simplification, term
  actual
 has type
  label (some source) = parent
but is expected to have type
  parent = label (some source)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerNativeParentIncidence; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerNativeParentIncidence.log
