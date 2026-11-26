Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[470/470] Compile LNF.Reducible.SourceCallerRetainedMixedHistory
LNF/Reducible/SourceCallerRetainedMixedHistory.lean:140:59: error: Invalid projection: Projections extract constructor fields for one-constructor inductive types. The expression
  equal
has type `(a, b) = (source, target)` which has no fields.
LNF/Reducible/SourceCallerRetainedMixedHistory.lean:140:80: error: Invalid projection: Projections extract constructor fields for one-constructor inductive types. The expression
  equal
has type `(a, b) = (source, target)` which has no fields.
LNF/Reducible/SourceCallerRetainedMixedHistory.lean:143:47: error: Insufficient number of fields for `⟨...⟩` constructor: Constructor `Eq.refl` does not have explicit fields, but 2 were provided
LNF/Reducible/SourceCallerRetainedMixedHistory.lean:137:70: warning: This simp argument is unused:
  Prod.mk.injEq

Hint: Omit it from the simp argument list.
  [apply] simp only [sourceRetainedDeleteEdges, List.mem_filter, bne_iff_ne]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRetainedMixedHistory; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRetainedMixedHistory.log
