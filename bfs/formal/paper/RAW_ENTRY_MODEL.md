# Raw API one-step composition

This is deliverable 2 of [the existing D3 package](INITIALIZED_EXPECTATION_TARGET.md),
for `LEX:thm:correct`, `LEX:thm:complexity`, `LEX:complexity:probability`,
`LEX:lem:noop`, `LEX:extra:registration` and `LEX:extra:mixed_sequences`.
It creates no new major obligation. Acceptance and its exact source hashes
are recorded separately in `RAW_ENTRY_ACCEPTED.json` when the canonical audit
passes; successful diagnostic compilation alone gives no acceptance credit.

The target is the paper pseudocode under the existing word-RAM, indexed-list,
graph-row and dictionary operation laws. This work adds no dictionary layout,
Python/interpreter, ABI, compiler, packaging or concrete allocator requirement.

## Same execution and returned state

`PaperRawEntryProgram.step` takes an API action and the maintained state. Explicit
registration executes the accepted registration block. Insertion registers its
two endpoints using that same block; deletion registers none. The actual arc
query and at most two actual position queries select the inert or active arm.
Inert calls execute both graph-row edits. Active calls execute the accepted
cached update. Every phase consumes the dictionaries and registers returned by
the previous phase on the same seed. Ghost graph/order witnesses select no arm.

`PaperRawDispatch.arc_decompose` equates the exact output and all charged work
with the post-registration proof view. `active_source` uses the existing cache
normalization equivalence to identify the active reference state. These are
equalities, not correctness of a separate cheaper algorithm.

The complete `PaperRawEntryMean.correct_mean` target was frozen before helpers
in [RAW_ENTRY_TARGETS.json](RAW_ENTRY_TARGETS.json). It concludes the exact
existing `PaperGrowingStored.step` value, the maintained model and the next
call's invariant, all returned representations, dictionary/tree/position growth,
and the expected cost. A future invariant, future table family, terminating run,
visit count or expected total cost is not an input.

The starting invariant includes the existing certificate/done/graph models,
empty memo, positions, cleared tree scratch and legal vertex labels. The starting
representation is supplied only for the old state. Registration, guard replies,
inert preservation and cached active reset derive the returned representation.
`PaperRawEntryLimits.after_registration` derives the dispatch's numeric margins
after actual automatic registration from the original caller's margins and
proved counter/record growth.

## Probability, work and remaining domains

The mean is the existing finite uniform mean over affine hash seeds. The graph,
action, logical old state and old logical records/cursors are common across
seeds; concrete old dictionaries may depend on the retained seed and must
represent those same records. Returned logical records/cursors and source state
are common across seeds as conclusions. No fresh seed or independent new layout
is assumed between phases. The proof composes the existing justified operation
law, including resizing, and uses finite-mean linearity and monotonicity.

For the same call, the theorem proves

`mean(units(call)) <= 2^61 * stepBudget(action, E, V, order, source) * samples`.

`stepBudget` is the already defined registration/inert/active API budget: one
for registration, two for an inert arc call including endpoint preparation,
and the suffix/edited-degree expression plus constant allowances for an active
call. The large universal constant is a composition allowance, not a timing
measurement. No runtime table or benchmark changed.

This is an unconditioned retained-seed statement for common logical inputs.
It asserts no conditional latency bound after observing hash-dependent costs,
and permits no edit policy depending on secret hash randomness by inference.
Initialized finite-history composition and exact manuscript quantifier
reconciliation remain D3 deliverables 3 and 4.

`Domains` contains only old numeric word/capacity margins and input labels. Its
suffix/degree envelope is a proof index, not a runtime branch or an assumed
number of visits. The intermediate margins are derived. D4 must still derive
global label, timestamp, handle/address and capacity domains and simultaneous
mathematical storage. A per-call record-growth inequality is not the paper's
simultaneous space theorem. No host allocator theorem is required.

## Exact original bytes and bounded attempts

The original unelaborated program and invariant specification are retained in
`evidence/rawentry_00/`, with their original hashes in the complete target.
The compiler required a record-update layout repair and a local binder rename
from `given` to `value`. The exact before/after text, failed logs and hashes are
in `RAW_ENTRY_LAYOUT_REPAIR.json` and `RAW_ENTRY_BINDER_REPAIR.json`. Program
tokens and mathematical statements are preserved; original text bytes are not
relabeled as current source. The complete target header is unchanged.

Attempts 1-6, 7-12 and 13-18 have distinct bounded strategy blocks and a single
unreset counter. The two source-bound reviews retain every input/log pin. The
last block freezes the eight compiled phase sources and works only at the final
API/source boundary. Attempt 14 compiled the complete 662-module closure. The
canonical acceptance run uses the unchanged request-v2 driver, exact types,
allowed axioms and fresh imported-kernel replay; diagnostic caches cannot
replace those checks. Lean remains `leanprover/lean4:v4.35.0-rc3`, and local and
server resource safeguards and source-size limits remain in force.

Terminal middle diagnostics 02-13 are now in reachable Git evidence storage.
Their exact sources, logs and original paths are recoverable through
[`rawentry-14.index.json`](../history/segments/rawentry-14.index.json) and the
existing `archive_history.py` reader. All physical Lean sources, original
unelaborated files, first/latest freezes and final accepted evidence remain.
The original receipt paths and hashes are unchanged.
