Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[444/444] Compile LNF.Reducible.SourceRebuildPendingSemanticSuffix
LNF/Reducible/SourceRebuildPendingSemanticSuffix.lean:90:4: error: Type mismatch: After simplification, term
  reduced
 has type
  (∃ position,
        index.toNat ≤ position ∧
          (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)) ∧
      (match before.heap visited with
        | some (Object.set entries) => some (decide (Value.integer candidate ∈ entries))
        | x => none) =
        some false ↔
    candidate = child ∨
      (∃ position,
          (index + 1).toNat ≤ position ∧
            (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)) ∧
        (match nextHeap visited with
          | some (Object.set entries) => some (decide (Value.integer candidate ∈ entries))
          | x => none) =
          some false
but is expected to have type
  (∃ position,
        index.toNat ≤ position ∧
          (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)) ∧
      (match before.heap visited with
        | some (Object.set entries) => some (decide (Value.integer candidate ∈ entries))
        | x => none) =
        some false ↔
    candidate = layout.label (some decoded) ∨
      (∃ position,
          (index + 1).toNat ≤ position ∧
            (encodeNodes layout.label (successors (some node)))[position]? = some (Value.integer candidate)) ∧
        (match nextHeap visited with
          | some (Object.set entries) => some (decide (Value.integer candidate ∈ entries))
          | x => none) =
          some false
LNF/Reducible/SourceRebuildPendingSemanticSuffix.lean:89:34: warning: This simp argument is unused:
  label

Hint: Omit it from the simp argument list.
  [apply] simp only [unvisited, and_true] at reduced

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingSemanticSuffix; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingSemanticSuffix.log
