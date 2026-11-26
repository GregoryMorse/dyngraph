Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[451/451] Compile LNF.Reducible.SourceRebuildPendingKeyRows
LNF/Reducible/SourceRebuildPendingKeyRows.lean:36:12: error: unexpected token 'prefix'; expected '⟩'
LNF/Reducible/SourceRebuildPendingKeyRows.lean:36:4: error: `obtain` requires either an expected type or a value.
usage: `obtain ⟨patt⟩? : type (:= val)?` or `obtain ⟨patt⟩? (: type)? := val`
LNF/Reducible/SourceRebuildPendingKeyRows.lean:36:18: error: unexpected token ','; expected ':'
LNF/Reducible/SourceRebuildPendingKeyRows.lean:40:34: error: unexpected token ':='; expected ':'

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingKeyRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingKeyRows.log
