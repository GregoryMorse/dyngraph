Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[272/272] Compile LNF.Reducible.SourceCallerConstructorRowDomains
LNF/Reducible/SourceCallerConstructorRowDomains.lean:324:6: error: Type mismatch: After simplification, term
  second
 has type
  ((match after.heap layout.successors with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = root ∨
        (match constructed.heap layout.successors with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none) ∧
    ((match after.heap intervals with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = root ∨
        (match constructed.heap intervals with
          | some (Object.dictionary entries iterationOrder) => entries key
          | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
          | x => none) ≠
          none)
but is expected to have type
  ((match after.heap layout.successors with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = root ∨ key = 0) ∧
    ((match after.heap intervals with
        | some (Object.dictionary entries iterationOrder) => entries key
        | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
        | x => none) ≠
        none ↔
      key = root ∨ key = 0)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructorRowDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructorRowDomains.log
