# Checked stored CPU depth operations

Attempt **796** checks 30 named statements in four modules under Lean
`leanprover/lean4:v4.35.0-rc3`. The cumulative public-source component baseline is
**681 named statements / 127 named modules / 882 dependency modules**. Source,
named types, allowed axioms and cache lineage were independently reconciled.
This is a component check; final whole-source/imported-kernel acceptance and
the full-paper goal remain open.

The new programs lower the **six original `BackendDepth.bump` operations** and
the original `DepthTest` read/literal/comparison. Their logical effects are
proved equal to those original procedures. The depth word occupies its existing
reserved CPU-bank slot. Full bank representation, `CoreRep`, `Cache` and the
outer limit/counters/incoming/owned frame are preserved along the actual
execution. State-only procedures erase the measured execution and retain no
event list or cost writer.

Readiness accepts an arbitrary incoming depth word. It assumes neither zero nor
data-width typing. The typed-reference theorems retain an explicit observation
of the **actual input RAM depth word**; the bank representation derives logical
typing from that observation. Original initialization must establish it in the
enclosing algorithm. This obligation has not been replaced by a desired output
or readiness contract.

The exact CPU primitive counts are:

| Original operation | Count |
| --- | ---: |
| Increment depth | 29 |
| Decrement depth | 30 |
| Test depth for zero | 12 |

Both subtraction borrow branches are counted. The test flag equals zero-testing
the actual stored RAM word. Both bump and test preserve actual RAM fuel, using
the checked memory representation and unchanged reference core. These are
prepared execution counts, excluding host Lean evaluation, source/AST
construction, allocation/lifetimes and enclosing controller/code ownership.

Attempt 795 failed only at the downward exact-count proof: the two-event
subtraction trace needed the existing event-length theorem instead of `rfl`.
Its full source and compiler evidence remain unchanged and archived. Runtime
definitions, theorem headers, exact targets and limits were preserved for 796.

Next are the original depth initializer and descent composition, followed by
resume/unwind and full unlink. Both original depth clears must remain. Enclosing
Core/Step/initialized history, initial physical representation, finite stored
controller/code ownership, simultaneous RAM, graph expectation, ordinary BFS,
both manuscripts and final source/kernel/CI/public-artifact/referee/submission
gates remain open. No Python implementation, manuscript or runtime table changed.

See [the itemized record](R11_depth_progress_796.json) and
[the independent validation](R11_public_component_796/validation.json).
