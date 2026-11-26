Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[445/445] Compile LNF.Reducible.SourceRebuildSemanticPreparation
LNF/Reducible/SourceRebuildSemanticPreparation.lean:50:92: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.integer` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Expression.integer`
  [apply] `Value.integer`
LNF/Reducible/SourceRebuildSemanticPreparation.lean:68:58: error: Application type mismatch: The argument
  obligation
has type
  SourceRebuildSuffixDebt after.heap visited (encodeNodes layout.label (successors (some node))) 0 candidate
but is expected to have type
  (∃ position, (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)) ∧
    nativeIntSetContains after.heap (Value.reference visited) candidate = some false
in the application
  remaining.mp obligation
LNF/Reducible/SourceRebuildSemanticPreparation.lean:69:13: error: Application type mismatch: The argument
  suffix
has type
  Exists.{1} fun position =>
    (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)
but is expected to have type
  Exists.{u_1 + 1} fun position =>
    (encodeNodes layout.label (successors (some node)))[position]? =
      some (?m.93 storage reads virtualLabel visitedOwned visitedTyped ⋯ address candidate position)
in the application
  And.intro suffix
LNF/Reducible/SourceRebuildSemanticPreparation.lean:71:37: error: Application type mismatch: The argument
  suffix
has type
  Exists.{u_1 + 1} fun position =>
    (encodeNodes layout.label (successors (some node)))[position]? =
      some (?m.93 storage reads virtualLabel visitedOwned visitedTyped ⋯ address candidate position)
but is expected to have type
  Exists.{1} fun position =>
    (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)
in the application
  And.intro suffix

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSemanticPreparation; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSemanticPreparation.log
