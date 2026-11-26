Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[448/448] Compile LNF.Reducible.SourceCallerSeedChildReads
LNF/Reducible/SourceCallerSeedChildReads.lean:17:25: error: unsolved goals
N : Type u
label : N → Int
value : Value
rest : List Value
ih :
  (∀ (value : Value), value ∈ rest → ∃ node, value = Value.integer (label node)) →
    ∃ nodes, encodeNodes label nodes = rest
range : ∀ (value_1 : Value), value_1 ∈ value :: rest → ∃ node, value_1 = Value.integer (label node)
node : N
same : value = Value.integer (label node)
nodes : List N
encoded : encodeNodes label nodes = rest
⊢ List.map (fun node => Value.integer (label node)) nodes = rest
LNF/Reducible/SourceCallerSeedChildReads.lean:17:46: warning: This simp argument is unused:
  encoded

Hint: Omit it from the simp argument list.
  [apply] simp [encodeNodes, same]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceCallerSeedChildReads.lean:52:36: error: No goals to be solved

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSeedChildReads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSeedChildReads.log
