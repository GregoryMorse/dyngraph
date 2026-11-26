# Actual dynamic dictionary request and history target

This implements the four exits of [LINEAR_DICTIONARY_CARD.md](LINEAR_DICTIONARY_CARD.md)
for `LEX:thm:complexity`, `LEX:complexity:probability` and `LEX:prop:verify`.
The prior accepted local resizer, probability laws and cursor are unchanged.
Exact acceptance, when obtained, belongs in `current_evidence.json`; this
description alone grants no proof credit.

## Same executed request, count and resize

`PaperRowLookup` proves that unique-key row permutations preserve lookup.
`PaperRowCounter` proves the erase cardinality identity. `PaperRowUpdate`
contains pure selected-row specifications, with global semantic filters
appearing only in propositions, not the runtime request.

`PaperLinearRequest.request` takes a cursor, retained seed, physical table,
stored counter and word-key action. It computes the actual route and probes
only that chain. Put/erase performs its actual charged chain edit and writes
one head. Presence/absence from the actual probe determines the changed
counter. There is no global record list, global length or global filter in
this procedure. Its target complete word allowance is
`2048*(selected_chain_length+1)`.

`PaperLinearDictionary.step` executes that request, passes its actual returned
table/counter to `PaperLinearPolicy.repair`, and installs the actual computed
cursor and table. The old representation invariant comprises valid cursor,
capacity `max(1,count)`, exact count, unordered rows and word-bounded unique
semantic records. Correctness derives every new field and reply. No next
invariant, response, load-maintained next state or complexity bound is a
caller contract.

`PaperAffineQuery` bounds actual route chains using the concrete pair law.
Route equality implies equality of the old coarse hash prefix. The numeric
capacity invariant implies load at most two at that coarse level. The
target means are at most 16384 for the actual request and 65536 for the SAME
request-plus-resize step, including dispatch. These are word-model costs,
not timing measurements or CPython pause bounds.

## Initialized retained-seed history

`PaperLinearHistory.create` explicitly writes the initial head at address 1,
initializes cursor/count and pays 512 fixed word operations, including the
two retained random-word fields and setup. Outside the one allocated head,
the table's empty values are a mathematical default extension, not a free
scan/clear of a full array. The random experiment draws one uniform odd
multiplier and one independent uniform offset, then retains them throughout.

`advance` calls the actual composed step. `loop` passes its result forward
in tail position and returns only the final state. No state or answer log is
retained. Accumulated cost is a ghost quantity, not a runtime integer field.
Each actual reply/counter and the cursor schedule are to be derived as
seed-independent consequences of correctness. Finite-sum linearity handles
cost correlations under that ONE seed; costs are not assumed independent.
The initialized-history target is
`262144*(number_of_requests+1)` expected word operations.

The explicit finite-word input domain is `width>=2` and every semantic live
count below `2^(width-2)`. The `Safe` predicate expresses that numeric word
capacity for the computed logical edit stream, including its final state.
It is not the former fixed-capacity load premise. The actual cursor policy
must derive each load and head-address bound. Word-key actions preserve key
and value bounds. Global client encoding must still instantiate this finite
domain; the local dictionary theorem does not choose word width for the whole
paper execution by assumption.

Expectation is an unconditioned uniform finite mean over all multiplier/offset
pairs. The semantic request stream is independent of hidden-seed layout and
timing observations. This is not a timing-conditioned adaptive-adversary claim.

## Remaining paper boundary

After acceptance, the SAME initialized LexBFS/static-verifier encoded requests
must instantiate this dictionary execution, including seed-independent graph
iteration. Request counts alone do not establish that lift. Global finite
words/addresses and whole-algorithm simultaneous storage, corrected component
accounting, ordinary BFS S05-S07 and final S08 remain in the ledger. No Python,
interpreter, ABI, compiler or host-allocation proof is required.

Acceptance: [attempt 04](evidence/dictionary_04/result.json),
467 source-bound modules / 2,577 declarations,
including 36 declarations in this card. All four local exits are checked.
Full-paper request/word instantiation and whole-algorithm space remain open;
continue with [PAPER_REQUEST_LIFT_CARD.md](PAPER_REQUEST_LIFT_CARD.md).
