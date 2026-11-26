Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[99/99] Compile LNF.Reducible.SourceDfsLegalHistoryOuterFields
LNF/Reducible/SourceDfsLegalHistoryOuterFields.lean:29:10: error: Type mismatch: After simplification, term
  child
 has type
  readAttribute middle.heap (Value.reference layout.tree) "succ" =
    (if depth = true then
        attributePut
          (attributePut
            (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
              (Value.reference layout.successors))
            "pred" (Value.reference layout.parents))
          "level" (Value.reference layout.levels)
      else
        attributePut
          (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
            (Value.reference layout.successors))
          "pred" (Value.reference layout.parents))
      "succ"
but is expected to have type
  readAttribute middle.heap (Value.reference layout.tree) "succ" = some (Value.reference layout.successors)
LNF/Reducible/SourceDfsLegalHistoryOuterFields.lean:33:10: error: Type mismatch: After simplification, term
  parent
 has type
  readAttribute middle.heap (Value.reference layout.tree) "pred" =
    (if depth = true then
        attributePut
          (attributePut
            (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
              (Value.reference layout.successors))
            "pred" (Value.reference layout.parents))
          "level" (Value.reference layout.levels)
      else
        attributePut
          (attributePut (attributePut (fun x => none) "virtual_root" (Value.integer root)) "succ"
            (Value.reference layout.successors))
          "pred" (Value.reference layout.parents))
      "pred"
but is expected to have type
  readAttribute middle.heap (Value.reference layout.tree) "pred" = some (Value.reference layout.parents)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsLegalHistoryOuterFields; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsLegalHistoryOuterFields.log
