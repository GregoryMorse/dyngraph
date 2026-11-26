Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[399/399] Compile LNF.Reducible.SourceCallerInsertionGraphInput
LNF/Reducible/SourceCallerInsertionGraphInput.lean:279:2: error: Type mismatch
  sourceRedSeqInsertionRun_fixedVertex_semanticGraphInputReads memory different domain address reads targetRead
    sourceAbsent targetAbsent retained run
has type
  ∃ current,
    GraphInputReads after.heap graph none current ∧
      ∀ (a b : V),
        some b ∈ current (some a) ↔
          match outcome, run with
          | SourceRedSeqInsertionOutcome.returned false, run => some b ∈ successors (some a)
          | x, run => a = source ∧ b = target ∨ some b ∈ successors (some a)
but is expected to have type
  ∃ current,
    GraphInputReads after.heap graph none current ∧
      ∀ (a b : V),
        some b ∈ current (some a) ↔
          match outcome, run with
          | SourceRedSeqInsertionOutcome.returned false, run => some b ∈ successors (some a)
          | x, run => a = source ∧ b = target ∨ some b ∈ successors (some a)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerInsertionGraphInput; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerInsertionGraphInput.log
