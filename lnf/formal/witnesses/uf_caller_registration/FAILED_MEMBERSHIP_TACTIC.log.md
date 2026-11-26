Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[307/307] Compile LNF.Reducible.SourceUfCallerRegistration
LNF/Reducible/SourceUfCallerRegistration.lean:83:44: error: unknown tactic
LNF/Reducible/SourceUfCallerRegistration.lean:81:2: error: unsolved goals
case pos
heap : Heap
successors : Nat
x key : Int
absent : readSubscript heap (Value.reference successors) (Value.integer x) = none
⊢ key = x → readSubscript heap (Value.reference successors) (Value.integer key) = none

case neg
heap : Heap
successors : Nat
x key : Int
absent : ¬readSubscript heap (Value.reference successors) (Value.integer x) = none
⊢ key = x → ¬readSubscript heap (Value.reference successors) (Value.integer key) = none
LNF/Reducible/SourceUfCallerRegistration.lean:79:96: error: unsolved goals
case neg
heap : Heap
successors : Nat
x y key : Int
same : ¬y = x
⊢ key ∈ sourceUfNewlyAdded heap successors x y ↔
    (key = x ∨ key = y) ∧ readSubscript heap (Value.reference successors) (Value.integer key) = none
LNF/Reducible/SourceUfCallerRegistration.lean:89:54: error: unsolved goals
case pos
heap : Heap
successors : Nat
x y : Int
same : ¬y = x
first : readSubscript heap (Value.reference successors) (Value.integer x) = none
second : readSubscript heap (Value.reference successors) (Value.integer y) = none
⊢ ¬x = y
LNF/Reducible/SourceUfCallerRegistration.lean:93:47: warning: This simp argument is unused:
  ne_comm

Hint: Omit it from the simp argument list.
  [apply] simp [sourceUfNewlyAdded, same, first, second]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfCallerRegistration; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfCallerRegistration.log
