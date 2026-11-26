# Physical unlink and full-chain reference costs

This component connects the actual shared-RAM unlink worker to the existing
logical and word-level cost analyses. Runtime definitions are unchanged;
profiles and visit counters remain proof observers.

`logicalVisits` counts descent decisions, including the terminal decision,
using the logical backend's actual fuel, tests, load and continuation.
`physical_visits_equal` proves equality with `UnlinkMachine.visits` under
the same incoming `PhysicalStack.Rep`, bank geometry and reserved stack
budget used by the existing correctness theorem. The induction uses the
proved kernel footprint, guard agreement, loaded-state refinement and
continuation refinement. Fuel decrease and remaining stack admission are
derived at each successor. There is no supplied future cost, height or
visit-count contract.

Let `u` be the fixed allowance in `R11_LOOP_COST_MODEL.md`, and let
`C = 5*u + 16`. Logical visits are bounded by the existing logical unlink
profile's work. Consequently actual physical unlink costs at most
`C * logicalUnlinkWork + 8`, and at most `C*128 * wordUnlinkWork + 8`
using the prior logical-to-word comparison. `unlink_correct_cost` combines
the output representation and cost bound over the same incoming states.

The whole chain profile follows the existing `PhysicalKernels.unlinkChain`:

1. Push the four-word root frame.
2. Run unlink setup and compute/store the actual word fuel.
3. Execute the two-pass physical unlink worker.
4. Pop the root frame.
5. Execute the head-input register moves.
6. Execute the actual head-write WordProgram.

The root push, preparation, pop, head-input program and head-write stage
each cost at most `u` in the selected operation model. The wrapper charges
12 additional control units. The inner unlink adds at most eight units
beyond `C` times its reference work. Let `A = C + 5*u + 20`.
Since the existing logical whole-chain work includes its unlink tail plus
at least one, the physical whole-chain charge is at most `A` times that
logical work, and at most `A*256` times existing word-chain work.
`chain_correct_cost` proves output representation and this cost together.

With the existing valid lazy-bank representation and the actual incoming
hash query equality, the represented word-chain theorem and bucket/collision
bound give physical whole-chain charge at most
`A*256*16384 * (1 + collisions)`. These are actual bank/hash validity
conditions, not a constant-time dictionary assumption. They still need
instantiation at all enclosing bank calls and combination with the seeded
experiment/history bounds.

The unit model remains the selected abstract word-RAM model from the two
preceding model documents. This is not a Lean/CPython latency theorem or
complete normalization to manuscript representation primitives. No new
runtime counters or memory-space theorem are introduced. Enclosing bank
setup/hash/return, overwrite/put/compacting erase, migration/controller/Core/
Step/History charges, simultaneous program/control/data RAM, graph/original-
label/allocator coupling and the expected full-update theorem remain open.
Global registration, fresh whole-project source/kernel/CI, manuscript and
submission gates also remain open. This component does not finish R06/R11.
