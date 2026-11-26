Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[272/272] Compile LNF.Reducible.SourceCallerConstructorRowDomains
LNF/Reducible/SourceCallerConstructorRowDomains.lean:322:39: error(lean.unknownIdentifier): Unknown identifier `initialized.heap`
LNF/Reducible/SourceCallerConstructorRowDomains.lean:324:42: error(lean.unknownIdentifier): Unknown identifier `initialized.heap`
LNF/Reducible/SourceCallerConstructorRowDomains.lean:326:6: error: Type mismatch: After simplification, term
  added key
 has type
  (readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔
      key = root ∨ readSubscript initialized✝.heap (Value.reference layout.successors) (Value.integer key) ≠ none) ∧
    (readSubscript after.heap (Value.reference intervals) (Value.integer key) ≠ none ↔
      key = root ∨ readSubscript initialized✝.heap (Value.reference intervals) (Value.integer key) ≠ none)
but is expected to have type
  (readSubscript after.heap (Value.reference layout.successors) (Value.integer key) ≠ none ↔ key = root ∨ key = 0) ∧
    (readSubscript after.heap (Value.reference intervals) (Value.integer key) ≠ none ↔ key = root ∨ key = 0)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructorRowDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructorRowDomains.log
