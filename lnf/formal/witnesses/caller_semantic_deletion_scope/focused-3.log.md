Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[396/396] Compile LNF.Reducible.SourceCallerSemanticDeletionScope
LNF/Reducible/SourceCallerSemanticDeletionScope.lean:108:6: error: Type mismatch: After simplification, term
  encodeNodes_member graph.label graph.injective (some b) (successors (some a))
 has type
  Value.integer (graph.label (some b)) ∈ encodeNodes graph.label (successors (some a)) ↔ some b ∈ successors (some a)
but is expected to have type
  decide (Value.integer (graph.label (some b)) ∈ encodeNodes graph.label (successors (some a))) = true ↔
    some b ∈ successors (some a)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSemanticDeletionScope; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSemanticDeletionScope.log
