Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[419/419] Compile LNF.Reducible.SourceRebuildFirstRootPop
LNF/Reducible/SourceRebuildFirstRootPop.lean:94:59: error: Application type mismatch: The argument
  pop
has type
  arrayPopLast constructed.heap (Value.reference stack) = some (tuple, popped)
but is expected to have type
  some ?m.146 = some ?m.147
in the application
  Option.some.inj pop
LNF/Reducible/SourceRebuildFirstRootPop.lean:96:65: error(lean.unknownIdentifier): Unknown constant `Nat.array`

Note: Inferred this name from the expected resulting type of `.array`:
  Nat
LNF/Reducible/SourceRebuildFirstRootPop.lean:97:64: error(lean.unknownIdentifier): Unknown constant `Nat.array`

Note: Inferred this name from the expected resulting type of `.array`:
  Nat
LNF/Reducible/SourceRebuildFirstRootPop.lean:98:41: error: Type mismatch: After simplification, term
  nodeRead
 has type
  (match replaceObject constructed.heap stack (Object.array []) address with
    | some (Object.dictionary entries iterationOrder) => entries 0
    | some (Object.array entries) => entries[0]?
    | x => none) =
    some (Value.integer node)
but is expected to have type
  0 = node
LNF/Reducible/SourceRebuildFirstRootPop.lean:99:40: error: Type mismatch: After simplification, term
  preRead
 has type
  (match replaceObject constructed.heap stack (Object.array []) address with
    | some (Object.dictionary entries iterationOrder) => entries 1
    | some (Object.array entries) => entries[1]?
    | x => none) =
    some pre
but is expected to have type
  Value.none = pre

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildFirstRootPop; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildFirstRootPop.log
