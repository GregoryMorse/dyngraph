# Shared initializer and mixed updates: actual stored BFS view

Two new modules, with 14 statements, compile cleanly on Lean 4.35.0-rc3:

| Module | Result |
| --- | --- |
| `ArxivBFSStoredProjection` | Six statements derive ordinary BFS validity, actual shortest stored levels, decoded earliest parents, the level-map domain, numbering, boundaries and graph relation from the maintained state. The existing pooled initializer establishes this view. |
| `ArxivBFSInitializedStoredView` | Eight statements compose that view through the existing backend initializer and arbitrary mixed insertion/deletion runner. Actual primitive level and position reads return the proved values; numbering is one-based. Registration preserves the finite universe's root and uniqueness. |

`initialized_view` retains the exact initial-world and backend-law
hypotheses of `WordGraphTreeInitializedSequence.correct_cost` and calls
that same initializer and runner. It assumes no valid future view,
intermediate order or resulting map. The proof does not introduce another
BFS algorithm. This follows the shared-projection route frozen in
`R02_statement_mapping.json`.

The first stored-field compiler check exposed a reducible-field rewrite;
its exact source/log are preserved and the proof-only repair passed.
The first pipeline attempt failed in the driver before Lean started; its
driver and source are preserved. The next attempt exposed a list-uniqueness
proof, whose repair passed. The compiler checks ran through the existing
local quota guard, peaking below 1.25 GB aggregate commitment.

The complete 1,112-module dependency source closure is frozen in
`R15_projection_source_audit_01/submitted_sources.zip`. Its new statements
are source-checked only: the fresh component source/type/axiom/kernel audit
is prepared but has not launched. No acceptance credit or manuscript-row
completion is inferred from compiler success.

Concrete bounded-bank instantiation and all-call word safety, cold
construction, allocator/control lifetimes, expected dictionary/graph time,
total simultaneous RAM and all whole-paper gates remain open. The view
proves linked order and one-based positions; it does not prove a
constant-time inverse-index query. The legacy Appendix routines and their
relative-order stability promises are not inferred equivalent. The revised
manuscript still needs the explicit algorithm adoption required by R02.

The separate unchanged-insertion guard component now has a fully
reconciled 12-statement/19-source/kernel receipt. It assumes normalized
old maps and is not a Python/heap refinement. Both sets of results are
distinct from the registered 7,370-declaration inventory and backend
641/3,383 receipt. No Python or benchmark source changed in this round.

Next: finish the active native-cost screen, then run the frozen projection
closure on an authorized capped server and inspect complete types/axioms
and imported-kernel evidence before accepting this component. Preserve all
conditional backend hypotheses and remaining obligations.
