# Lean notes (R09)

Toolchain `leanprover/lean4:v4.35.0-rc3`, core only, build with `lake build` through
`lnf/formal/tools/memory_exec.py` run from `sccreach/formal` (run lake from there, not from the repository root:
the root has no `lean-toolchain` and elan installs another toolchain).

Module system findings (spike, `evidence/R09`):

- Every file begins with `module`; imports are `public import` when downstream modules must see the declarations.
- Definitions that downstream modules evaluate with `decide` or `rfl` need `@[expose]` inside a `public section`.
  Without it `decide` fails in the importing module ("failed to reduce", reduction stuck at `hidden 3`). With it, `decide` and `rfl`
  work across modules (`Audit.lean`).
- `lake build` of a `lean_lib` with `weakLeanArgs = ["-M","768","-j","1"]`: peak committed 489 MB for the five-file scaffold.
- `#print axioms` output in `Audit.lean`: `propext, Quot.sound` for `omega`-proved statements; `decide` statements are axiom free.
- `lake env lean File.lean` needs the imports built first.

## R11 decision: vertex sets are predicates, not bitmasks

The plan (binding decision) proposed `Nat` bitmasks. Changed, reason: the algorithms are written with set-builder comprehensions
(`{find(z) | z in pred[w], ...}`), unions over comprehensions and "any of" choices; with predicates `VSet n := Fin n -> Prop`
these are literal and `ext`/`simp` handle them, with bitmasks every one of them would need a fold lemma. Kernel evaluation (Appendix A,
n = 10) does not need bitmask sets: `SccReach/Test/KernelEval.lean` decides Warshall closure of the Appendix A graph over `Fin 10 -> Fin 10 -> Bool`
(reachability facts and the pair count 45) in well under a second, peak committed 511 MB for the whole build. R15 proves the Boolean closure equal to the
path relation, so concrete facts transfer to `Reaches`.
Cardinality `VSet.card` is classical (`cnt` over `List.finRange n`); lemmas `card_mono`, `card_lt_of_ssubset`, `card_le` give the termination measures.
Semantics of "remove some v"/"any of": a relation (small-step / big-step with a nondeterministic choice), not a choice-function argument
(equivalent, easier for lower bounds "exists a run" and upper bounds "every run"); to be recorded again in R19.
