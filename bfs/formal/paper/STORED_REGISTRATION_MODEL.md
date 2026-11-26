# Stored registration and the old cache invariant

This card advances S02.correct/S02.termination for `LEX:extra:registration`,
`LEX:thm:correct` and `LEX:extra:mixed_sequences`. The exact target and bounded
audit budget are in [STORED_REGISTRATION_CARD.json](STORED_REGISTRATION_CARD.json).

`PaperStoredRegistration.register` reads the cached node from the actual heap.
For a cell, it executes indexed member insertion and, if the cell was empty,
appends its handle to the actual outer live-cell list. No member or cell-order
scan occurs. The certificate records, cell map, done map and next-slot counter
are retained in that branch.

For the singleton done leaf, it executes the existing local certificate fork
to synthesize the omitted root split. The old root handle becomes the root
branch; two fresh children hold the completed root and the new residue cell.
The program updates the root's actual done-map entry, the new cell-node map
entry, outer/member links, next-slot counter and cached handle. This preserves
the parent-before-child handle order and the exact allocated footprint.

The ghost fringe equalities are derived from the old linked-store invariant.
They are not supplied as new-state contracts. The new certificate history is
proved equivalent to the canonical registration edit, which the prior card
proved equal to fresh replay on the enlarged universe. The program retains
the visited store and selected order. `grow` installs that exact machine in
the graph state and increments the registered counter; `grow_correct` targets
the entire enlarged-universe joint model, including the unchanged order
indices, parent/tree fields, levels and boundaries.

The old `Cache` predicate is explicit. Its witness describes the existing
physical certificate and cached rightmost cell with a positive partition
handle, or the entire singleton done leaf. `register_correct` takes this old
invariant and proves the returned cache valid. No new cache or joint invariant
is an input. The [computed initializer](CACHE_INITIALIZATION_MODEL.md) now
discharges initialization and composes isolated registration blocks.
The later [active cache repair](CACHE_REPAIR_MODEL.md) now proves preservation
with suffix-sized walk counts. This registration step alone cannot
close the initialized pipeline. The later [growing-history proof](GROWING_HISTORY_MODEL.md)
now supplies that correctness composition. The paper's expected-time
registration claim remains open; this step is not an expected-time theorem.

The local selected-charge targets are 15 for member/outer insertion, 64 for
registration and 69 after graph-state installation. They count selected
link/node/map/control units under the existing definitions, not the complete
word-RAM time or dictionary expectation. Global word/address room, remaining
operation normalization, expected dictionary laws and simultaneous modeled
space stay separate. New vertices' isolated-row input law permits the prior
`closed_growth` theorem to derive graph closure for the next arc update.

This verifies mathematical pseudocode and representation invariants. Python,
interpreter behavior, ABI/compiler output, host packaging and concrete runtime
allocation are outside the task.

Accepted stored-registration attempt 04 covers 304 source-bound modules and
1,602 theorem statements, including 18 new declarations. Seventeen paper
modules were freshly compiled; 287 unchanged dependencies were reused from the
fully fresh rank-03 audit after source and all three object hashes were checked.
Fresh imported-kernel replay includes all sources and generated audit roots.
This receipt is for the conditional step. The later cache-initialization
receipt discharges initialization, and the later cache-repair receipt supplies
active maintenance. The later growing-history receipt supplies composition;
expected time remains open.
