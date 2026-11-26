Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[387/387] Compile LNF.Reducible.SourceCallerDeletionKeyCoverage
LNF/Reducible/SourceCallerDeletionKeyCoverage.lean:106:4: error: Type mismatch: After simplification, term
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
        (match before.heap layout.successors with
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

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerDeletionKeyCoverage; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerDeletionKeyCoverage.log
