Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[440/440] Compile LNF.Reducible.SourceRebuildConstructedKeys
LNF/Reducible/SourceRebuildConstructedKeys.lean:42:23: error: Application type mismatch: The argument
  absent
has type
  ¬Value.integer key ∈ previous
but is expected to have type
  ¬Value.integer key ∈ previous ∧ ¬key = node
in the application
  And.intro absent
LNF/Reducible/SourceRebuildConstructedKeys.lean:42:38: error: Application type mismatch: The argument
  fresh
has type
  ¬node = key
but is expected to have type
  some key ≠ none
in the application
  Ne.symm fresh
LNF/Reducible/SourceRebuildConstructedKeys.lean:44:23: error: Application type mismatch: The argument
  absent
has type
  ¬Value.integer key ∈ previous ∧ ¬key = node
but is expected to have type
  ¬Value.integer key ∈ previous
in the application
  And.intro absent
LNF/Reducible/SourceRebuildConstructedKeys.lean:44:38: error: Application type mismatch: The argument
  fresh
has type
  ¬none = some key
but is expected to have type
  key ≠ node
in the application
  Ne.symm fresh
LNF/Reducible/SourceRebuildConstructedKeys.lean:39:53: warning: This simp argument is unused:
  Option.noConfusion

Hint: Omit it from the simp argument list.
  [apply] simp only [member, not_or, Option.some.injEq, ne_eq, not_false_eq_true, and_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildConstructedKeys.lean:39:72: warning: This simp argument is unused:
  not_false_eq_true

Hint: Omit it from the simp argument list.
  [apply] simp only [member, not_or, Option.some.injEq, ne_eq, Option.noConfusion, and_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildConstructedKeys.lean:39:90: warning: This simp argument is unused:
  and_true

Hint: Omit it from the simp argument list.
  [apply] simp only [member, not_or, Option.some.injEq, ne_eq, Option.noConfusion, not_false_eq_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildConstructedKeys.lean:100:21: error: Application type mismatch: The argument
  absent
has type
  ¬Value.integer key ∈ previous ∧ ¬none = some key
but is expected to have type
  ¬Value.integer key ∈ previous
in the application
  And.intro absent
LNF/Reducible/SourceRebuildConstructedKeys.lean:102:35: error: Application type mismatch: The argument
  absent
has type
  ¬Value.integer key ∈ previous
but is expected to have type
  ¬Value.integer key ∈ previous ∧ ¬none = some key
in the application
  ⟨different, absent⟩
LNF/Reducible/SourceRebuildConstructedKeys.lean:97:37: warning: This simp argument is unused:
  Option.noConfusion

Hint: Omit it from the simp argument list.
  [apply] simp only [ne_eq, Option.some.injEq, not_false_eq_true, and_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildConstructedKeys.lean:97:56: warning: This simp argument is unused:
  not_false_eq_true

Hint: Omit it from the simp argument list.
  [apply] simp only [ne_eq, Option.some.injEq, Option.noConfusion, and_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceRebuildConstructedKeys.lean:97:74: warning: This simp argument is unused:
  and_true

Hint: Omit it from the simp argument list.
  [apply] simp only [ne_eq, Option.some.injEq, Option.noConfusion, not_false_eq_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildConstructedKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildConstructedKeys.log
