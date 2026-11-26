# Actual bank-loop operation costs

`WordHashPhysicalLoopCost` instruments the current finite-phase stack
instructions, existing executed WordProgram charges, actual guard decisions,
and the actual lookup and two-pass unlink control flow. Its counters and
returned profiles are proof observers; runtime lookup/unlink do not allocate
these counters. The output-erasure theorems identify the existing procedures
used by initialized History. No replacement efficient algorithm or new
correctness contract is supplied.

The finite bank-kernel inventory is already complete. `bankBudget` sums the
existing `WordProgram.bound` of its 27 entries, with a terminal one. Membership
proves a uniform kernel-body bound independent of width, graph size, updates,
hash draws and execution states. This does not supply a whole dictionary
operation as a constant-time primitive: loop visits are charged separately.

Let `g` be the sum of the existing `testWork` for lookup-active, unlink-null,
unlink-missing and unlink-match guards, plus 100. The fixed allowance is

`u = 512 * (bankBudget + 100) + g + 100`.

The existing finite-phase instruction/list bounds provide the factor 512.
The additional 100 instruction-bound units cover the fixed four-word push
and pop lists, eleven-instruction restore list, back list, and decrement.
Unused alternatives are overcounted deliberately. Each nested WordProgram
uses its executed charge and is bounded using the actual inventory.

| Additional control in the observer | Charge |
| --- | ---: |
| Kernel invocation/return | 2 |
| Step, continue wrappers | 4, 6 |
| Resume comparison/branch and wrapper | 8 on back path, 10 on restore/write path |
| Fuel test/terminal return | 4 |
| WordProgram guard/branch | Existing `testWork` plus 1 |
| Advance final call/decision | 2 |
| Terminal descent dispatch/return | 4 |
| Nonterminal descent, depth increment and tail transfer | 8 |
| Unwind branch, depth decrement and tail transfer | 8 |
| Initial depth literal and whole unlink wrapper | 4 |
| Query budget expression/store and preparation wrapper | Existing `expressionWork` plus 1 plus 4 |
| Query wrapper around preparation and lookup | 2 |

These retain the abstract selected word-RAM unit model from
`R11_STACK_PHASE_MODEL.md`; they are not Lean/CPython latency or allocation
measurements, or a final normalization to the manuscript's representation
primitives. Read-only operand/program/list ownership, nested fixed control
placement and simultaneous storage remain separate obligations.

The principal unlink bound uses `UnlinkMachine.visits`, counting advance
decisions including the terminal decision. Descent is bounded by
`(4*u+8)*visits`. Unwind is bounded by `(u+8)*depth+4`. The existing proved
depth/visits identity connects those two passes, giving total unlink cost
at most `(5*u+16)*visits+8`. The fuel bound is a corollary, rather than the
only cost theorem. Lookup counts executed step iterations and has cost at
most `(2*u+8)*(lookupVisits+1)`.

For lookup, `step_store` identifies the actual physical step's Store with
the existing `InteriorLookup.step`. The reference-work bridge proves
`lookupVisits+1 <= (InteriorLookup.profile state.store).work`, and hence
the actual lookup profile costs at most `(2*u+8)` times that existing work
measure. This is a connection between the current executed loop and its
previous cost model, rather than only a new counter bounded by fuel.
Unlink's actual visits still need the corresponding logical-cost and
randomized-bank coupling in the higher composition.

The query composition includes the actual query-setup WordProgram, budget
expression evaluation, fuel-register write and lookup. Its erasure targets
`PhysicalKernels.query`, the procedure invoked by bank operations. Prepared
Store equality links it to `InteriorLookup.prepared`; the full query profile
is bounded by `(2*u+8)*InteriorLookup.queryCharge` on the same incoming Store.
This covers the query kernel including preparation, not the enclosing bank's
hash/setup/return wrappers.

The word-size guard is discharged by the existing History layout. The
theorems do not assume a future event count or a supplied operation-cost
contract. Remaining composition includes bank setup/return, compacting erase,
controller/migration, Core, producer/preparation/Step, initialized History,
graph/allocator/original-label calls, suffix accounting, and expected full
update time. Complete total RAM, Python refinement, global source/CI and
submission gates remain open. These loop results do not complete R06/R11.
