Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[412/412] Compile LNF.Reducible.SourceRedSeqAcceptedNextDeletion
LNF/Reducible/SourceRedSeqAcceptedNextDeletion.lean:68:10: error: Type mismatch: After simplification, term
  equal
 has type
  (match tree.parent target with
    | none => Value.none
    | some node => Value.integer (layout.children.label node)) =
    Value.integer (layout.children.label source)
but is expected to have type
  (match ?m.295 with
    | none => Value.none
    | some node => Value.integer (layout.children.label node)) =
    match ?m.296 with
    | none => Value.none
    | some node => Value.integer (layout.children.label node)

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRedSeqAcceptedNextDeletion; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRedSeqAcceptedNextDeletion.log
