# Checked actual CPU unlink round

Attempt **794** checks 20 named statements in four new modules under Lean
`leanprover/lean4:v4.35.0-rc3`. The cumulative public-source component baseline is
**651 named statements / 123 named modules / 878 dependency modules**. Exact
source, compiler, named-type and allowed-axiom evidence was retrieved and
independently reconciled. This is a component check; the final whole-source and
imported-kernel audit is pending. The full-paper goal remains active.

The checked procedures instantiate the **same `UnlinkFlow.flow` used by the
original unlink controller**: fuel/null/node-tag guards, record load, pair
comparison, clear or the original push/callback/decrement continuation, stored
tag and final tag test. The theorem refers to `WordHashUnlinkMachine.advance`.
It does not substitute the unused historical `UnlinkAdvance.advance` procedure.

The state-only runtime is proved to erase the measured branch procedure. Full
bank representation, `CoreRep` and `Cache` continue through the real trajectory;
limit, counters, depth, incoming words and owned words are preserved. Every
generic flow premise is instantiated by checked actual leaf procedures.
Continuing rounds strictly decrease the **actual stored RAM fuel**, using the
real `more_fuel` theorem and the checked memory representation. Decrease is not
an assumed field of a hypothetical forest or controller.

With `A = WordHashCommonROMNativeCall.allowance`, the measured CPU primitive
charges are:

| Procedure | Bound |
| --- | ---: |
| Original zero guard | 77 |
| Pair guard | 117 |
| Native kernel leaf | A + 55 |
| Original continuation | A + 2295 |
| Stored tag | 8 |
| Final tag test | 13 |
| Complete advance | 2A + 2706 |
| Complete round | 2A + 2719 |

These are execution counts in the CPU target model. They exclude host Lean
evaluation, source/AST construction, allocation/lifetimes and enclosing stored
controller/code ownership. They are not the graph-level expected-time theorem.
Initial bank/CoreRep/Cache hypotheses remain explicit.

The cost statements use the measured scalar expressions directly. Diagnostic
792 checks the profile-cost projection but reports kernel recursion even for
`rfl` conversion through the convenience `charge` definition. The failed
`def`-to-`abbrev` experiment was reverted. At 794, only the scalar aliases in
`Advance.correct_cost` and `Round.correct_cost` were definitionally expanded.
The source guard and independent validator compare normalized headers against
779: every other header byte, all parameters/predicates, numerical bounds and
all runtime/profile definition bodies are preserved. No assumption was added
and no bound was weakened. The exact expansion is pinned in `REVIEW.json`.

Attempts 779–793 remain archived, including both diagnostic-only bundles. None
contributes new paper-proof credit. The successful 794 receipt is separate;
historical evidence has not been relabelled as a passing run.

Actual depth operations, descent, resume/unwind, original prefix/suffix and full
`PhysicalBank.unlink` remain next. Both original depth clears must be retained.
Enclosing Core/Step/initialized-history composition, initial representation,
stored controller/code ownership, source construction, simultaneous RAM,
expected-time obligations, ordinary BFS, both manuscripts and final
whole-source/kernel/CI/public-artifact/referee/submission gates remain open.
No Python implementation, manuscript or runtime table changed in this work.

See [the itemized component record](R11_unlink_round_progress_794.json) and
[the independent validation](R11_public_component_794/validation.json).
