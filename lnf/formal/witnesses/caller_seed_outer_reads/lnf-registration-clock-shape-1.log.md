Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[449/449] Compile LNF.Reducible.SourceCallerRegistrationClockShape
LNF/Reducible/SourceCallerRegistrationClockShape.lean:22:29: error: Type mismatch: After simplification, term
  Eq.symm read
 has type
  some value = initReverseEntries 1
but is expected to have type
  value = Value.integer 0
LNF/Reducible/SourceCallerRegistrationClockShape.lean:24:31: error: Type mismatch: After simplification, term
  Eq.symm read
 has type
  some value = initReverseEntries 2
but is expected to have type
  value = Value.integer 0
LNF/Reducible/SourceCallerRegistrationClockShape.lean:25:6: error: unsolved goals
case neg
stamp : Int
value : Value
read : initReverseEntries stamp = some value
one : ¬stamp = 1
two : ¬stamp = 2
⊢ ∃ key, (key = 0 ∨ key ∈ []) ∧ value = Value.integer key
LNF/Reducible/SourceCallerRegistrationClockShape.lean:25:40: warning: This simp argument is unused:
  one

Hint: Omit it from the simp argument list.
  [apply] simp [initialDfsSnapshotPayload, two] at read

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceCallerRegistrationClockShape.lean:25:44: warning: This simp argument is unused:
  two

Hint: Omit it from the simp argument list.
  [apply] simp [initialDfsSnapshotPayload, one] at read

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceCallerRegistrationClockShape.lean:50:42: error: Type mismatch: After simplification, term
  Eq.symm read
 has type
  some value = if ending = ending + 2 then some (Value.integer 0) else some (Value.integer node)
but is expected to have type
  value = Value.integer node
LNF/Reducible/SourceCallerRegistrationClockShape.lean:197:60: error: Application type mismatch: The argument
  nodeNonzero
has type
  node ≠ 0
but is expected to have type
  SnapshotClockShape data vertices
in the application
  sourceCallerInsertionRegisterRun_clockShape memory reads invariant consistent unique shape values nodeNonzero
LNF/Reducible/SourceCallerRegistrationClockShape.lean:196:11: error: Tactic `rcases` failed: `x✝ : SourceCallerInsertionRegisterRun layout ?m.307 before ?m.305 →
  ∃ updated,
    DfsSnapshotReads (OwnedHeap.heap ?m.305) layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse
        updated ∧
      DfsRegistrationSnapshotInvariant updated (?m.307 :: vertices) ∧
        SnapshotChildParentConsistency updated.children updated.parents ∧
          SnapshotUniqueChildLists updated.children ∧
            SnapshotParentRootShape updated ∧
              SnapshotChildValues updated (?m.307 :: vertices) ∧
                SnapshotClockShape updated (?m.307 :: vertices)` is not an inductive datatype

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRegistrationClockShape; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRegistrationClockShape.log
