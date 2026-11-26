# Audited insertion-prefix semantics

Four statements in `ArxivBFSInsertionGuard.lean` passed a fresh 16-module
source build, literal-type and allowed-axiom checks, and fresh bundled-kernel
replay on Lean 4.35.0-rc3. The guarded local audit completed in 246.94 seconds
with 1,039,409,152 bytes peak committed memory under the existing limits.

| Statement | Exact scope |
|---|---|
| `new_head` | A defined tail level and absent head level reach the sweep with target `lx+1`, without reading the old head level or parent indices. |
| `started_level` | Every successful guard result has target `lx+1`; an old head has level at least `lx+1`. |
| `old_expression_agrees` | When an old head reaches the sweep, the corrected target equals the old conditional expression wherever that expression was defined. |
| `no_missing` | Guard reads are defined under the old valid BFS view, matching level/parent maps, and index-map membership for every emitted vertex. |

The program makes missing dictionary reads explicit as `Start.missing` and
models the source's short-circuit order. It gives no cost theorem. Its map
domain hypotheses are visible in the literal type; their instantiation from
actual initialization and every update branch remains outstanding. Index
ordering is not needed to prove read safety, and the theorem does not assert
that a successful or rejected guard gives a correct whole update.

`R15_guard_source_correspondence.json` checks the exact Python AST prefix,
the old conditional expression, and the current `level[x]+1` assignment.
The first three statements, the remainder of the ordinary function, and every
other function are unchanged from the preserved source. These source-shape
checks and the stated semantic mapping are not a Lean proof of a Python
interpreter, concrete dictionary representation or heap refinement.

The ledger records one focused R15 endpoint with two compiler checks. The
first diagnostic source and log are preserved. `BFS:revised:level_access`
is a checked component, not a completed algorithm claim. R08 remains an unmet
R15 prerequisite; full insertion, initialized histories, termination, runtime,
total RAM and final publication gates remain open. The registered inventory
remains 7370, separate from overlapping component receipts.
