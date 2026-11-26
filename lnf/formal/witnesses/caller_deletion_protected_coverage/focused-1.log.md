Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[388/388] Compile LNF.Reducible.SourceCallerDeletionProtectedCoverage
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:89:28: error(lean.unknownIdentifier): Unknown identifier `children`
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:89:37: error(lean.unknownIdentifier): Unknown identifier `intervals`
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:89:47: error(lean.unknownIdentifier): Unknown identifier `successors`
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:89:58: error(lean.unknownIdentifier): Unknown identifier `predecessors`
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:89:2: error: Type mismatch: After simplification, term
  coverage key
 has type
  ((match before.heap layout.dfs.successors with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = 0 ∨
        (match before.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none) ∧
    ((match before.heap layout.intervals with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        key = 0 ∨
          (match before.heap layout.successors with
            | some (Object.dictionary entries iterationOrder) => entries key
            | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
            | x => none) ≠
            none) ∧
      ((match before.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        (match before.heap layout.predecessors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none)
but is expected to have type
  ((match after.heap layout.dfs.successors with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = 0 ∨
        (match after.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none) ∧
    ((match after.heap layout.intervals with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        key = 0 ∨
          (match after.heap layout.successors with
            | some (Object.dictionary entries iterationOrder) => entries key
            | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
            | x => none) ≠
            none) ∧
      ((match after.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none ↔
        (match after.heap layout.predecessors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none)
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:94:75: error: unexpected token ')'; expected '}'
LNF/Reducible/SourceCallerDeletionProtectedCoverage.lean:122:75: error: unexpected token ':='; expected '}'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerDeletionProtectedCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerDeletionProtectedCoverage.log
