Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[427/427] Compile LNF.Reducible.SourceRebuildRootScanContinuation
LNF/Reducible/SourceRebuildRootScanContinuation.lean:58:6: error: Type mismatch: After simplification, term
  rootRead
 has type
  (match before.heap tree with
    | some (Object.attributes entries iterationOrder) => entries "virtual_root"
    | x => none) =
    some (Value.integer 0)
but is expected to have type
  (match nextHeap tree with
    | some (Object.attributes entries iterationOrder) => entries "virtual_root"
    | x => none) =
    some (Value.integer 0)
LNF/Reducible/SourceRebuildRootScanContinuation.lean:60:6: error: Type mismatch: After simplification, term
  parentRead
 has type
  (match before.heap tree with
    | some (Object.attributes entries iterationOrder) => entries "pred"
    | x => none) =
    some (Value.reference parents)
but is expected to have type
  (match nextHeap tree with
    | some (Object.attributes entries iterationOrder) => entries "pred"
    | x => none) =
    some (Value.reference parents)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildRootScanContinuation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildRootScanContinuation.log
