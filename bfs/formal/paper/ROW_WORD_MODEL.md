# Indexed rows in the existing pointer/word RAM

This is a D1/S03/S04 dependency of `LEX:extra:child_index`,
`LEX:thm:complexity` and `LEX:complexity:probability`.
It realizes the same `PaperChildIndex` append/erase operations and both
`appendErase` / `eraseAppend` orders. The graph corollary instantiates the
actual `PaperGraphIndex.edit`, including its outgoing and incoming rows.
The [card](ROW_WORD_CARD.md) fixes the target and verification boundary.

## Native records and actual dictionary fields

The computational model is the existing [pointer/record RAM](POINTER_MODEL.md)
combined with the accepted retained-seed word dictionary. `Native` contains
the native next/previous fields, payload fields and allocation frontier.
Heap/payload functions describe the contents of RAM records. They are neither
host closures assigned constant evaluation time nor values packed into one
dictionary word. A returned native state describes the effects on existing
memory; it does not copy the heap.

Index, head and count fields use the actual dictionary, with bounded keys:

| Tag | Owner | Slot | Meaning |
| --- | --- | --- | --- |
| 0 | row owner | vertex | node handle / absent |
| 1 | row owner | 0 | row head / absent |
| 2 | row owner | 0 | cached count (absent means zero) |

`program` takes native RAM state and ordinary scalar inputs, never the ghost
row lists or a desired next source state. It reads the real index reply and,
when needed, the real head/count replies. It executes the previously checked
closed first-order pointer code and sends three actual dictionary edits.
`metadata_correct` proves the resulting field representation. `correct` proves
the native result equals the source operation's native state and derives its
post-state word domain. The source state and row lists occur only in proofs.

The first-order clear/append/erase code already has complete instruction
semantics and store refinement. Its proven budgets are 25 / 75 / 109 words.
The wrapper additionally pays 128 words for bounded payload/frontier writes,
binding the returned pointers/native state and ordinary scalar control. This
is a fixed number of record/scalar operations, with no row iteration or heap
copy. Key construction/dispatch is charged 64 words per dictionary request;
entry control costs 128 and return costs 64. Dictionary internal execution is
charged separately by the proved dictionary law.

The generic pointer-domain theorem covers every expression and touched
address, not just the final heap. Cached optional pointers, fallback addresses,
loads and writes remain bounded. `Code.touched` is the existing proof observer;
the procedure constructs no footprint list at runtime.

## Invariants and derived costs

`Closed` states the local bounded-word input fields. Fresh-frontier margins
are one identifier for an edit and two for a transfer. The cached-count margin
is derived: the old linked-row invariant gives a duplicate-free list of
handles below the allocation frontier, hence `count <= nextId`. The caller
does not supply an increment-room, height, scan-count or total-cost contract.
The same source row model supplies intermediate validity for both transfer
orders. Post-state word closure is a conclusion of the concrete pointer and
dictionary edits.

| Actual client | Complete scalar words | Real dictionary requests |
| --- | ---: | ---: |
| Already-present append / absent erase | 256 | 1 |
| Append / erase (uniform bound) | <= 4,096 | <= 6 |
| Either two-row transfer | <= 8,256 | <= 12 |

These bounds cover the same code whose source result is proved. The expected
cost lift uses `PaperRequestMean.correct_mean` for that reply-driven program,
including the charged native instructions. Its full retained-seed constants
are 4,194,304 for an edit and 8,388,608 for a transfer. The raw theorem uses
finite-sum mean notation, so its right side is the constant times the number
of seed samples. Dictionary states may reflect all earlier operations and
may be correlated with their retained seed; no independent fresh layout is
assumed. Logical records and the native input are common to the seed family,
and reply correctness derives the common branch/result.

The graph corollary uses the actual outgoing/incoming indexed edits, their
old graph invariant and two dictionary states. They may use the same seed;
linearity of expectation needs no independence between them. Including graph
dispatch gives a complete joint constant 16,777,216 in the same mean notation.

## Remaining scope

Finite-history derivation of all word/address and record-room margins remains
in D4. This local component does not prove simultaneous space. In particular,
erase retains the source's inactive payload values and frontier: a final live
row count alone cannot discharge the global reclamation/storage obligation.
That obligation requires the actual mathematical memory lifetime/reuse model
and its proof, rather than ignoring those fields or assuming the space bound.

Stored row traversal, remaining tree/scalar/visited/done operations, the whole
active/all-entry composition, corrected component accounting, ordinary BFS and
S08 retain their existing exits. This component adds no whole-claim closure.
No Python syntax/interpreter, ABI, compiler, host packaging or concrete runtime
allocation theorem is a paper-completion requirement.
