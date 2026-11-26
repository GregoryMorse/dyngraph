# Shared indexed-list clients in the word model

This closes a necessary primitive dependency of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`. The actual source operations
are `PaperRecordingLinks.unlink`, `insertBefore`, `moveBefore` and `splice`.
[The card](INDEXED_WORD_CARD.md) fixes the local exits. Full higher-caller
composition and whole-paper expected time/space remain separate obligations.

## Sequencing and sparse field representation

`PaperRequestBind` sequences the already checked mathematical request syntax.
Its meaning theorem preserves the actual logical response, final records and
cursor, and adds scalar/request counts exactly. Scalar charges on a preceding
return are retained. Syntax and meters are proof observations, not runtime
logs, allocated continuations or host-language interpretation costs.

`PaperIndexedWordModel` uses bounded tagged keys for next/previous fields,
with a heap identity separating independent heaps. Tag 4 is next and tag 5
is previous. Keys pack `(tag,heap,address)` using bounded shifts/adds.
Payloads are word-valued addresses, not functions.

Absent entries use the source heap's default: self-links for the member heap,
or a fixed sentinel for an outer heap. A write equal to that default erases
the dictionary entry; other writes store their bounded address. Exact
read/write refinement and untouched-key frames cover these canonical edits.
The empty representation is an empty dictionary, with no artificial scan
over all possible addresses. `empty_closed` proves numeric pointer closure
for either default. Actual edits preserve that closure, and `word_domain`
derives packed-key, pointer and sentinel word bounds from the explicit
numeric input domain. No cost or desired next-state field is assumed.

## Same source edits and exact operation counts

`PaperIndexedWordProgram` executes the actual reads before their dependent
writes. Unlink reads predecessor/successor and performs two writes. Insertion
reads the pivot predecessor and performs the source's four writes in order.
The semantic row-edit functions are specifications; concrete execution uses
only the accepted dictionary request program and has no global-record input.

`PaperIndexedWordCompose` derives exact source heaps, numeric closure and
scalar/request meters for all four procedures:

| Operation | Source scalar words | Requests |
| --- | ---: | ---: |
| unlink | 64 | 4 |
| insert before | 64 | 5 |
| move before | 192 | 9 |
| splice, retain source | 128 | 5 |
| splice, drop source | 192 | 9 |

These are exact source-meter identities. The full word execution separately
pays request dispatch, encoding, default selection and dictionary internals.
Raw-heap refinement covers aliases and overwrite ordering; it does not add
freshness assumptions merely to simplify those equalities. The existing
source list-invariant theorems retain their own semantic preconditions.

## Actual member-address encoding

Member heaps use `IndexedCells.Address Nat = Sum Nat Nat`, distinguishing
sentinels and members. `PaperIndexedWordTransport` proves the explicit codec
`inl n -> 2*n`, `inr n -> 2*n+1` and its parity/shift inverse are bijective.
An input below `2^b` encodes below `2^(b+1)`. These are bounded shift/add and
shift/mask operations. Transport commutes with the actual source heap edits,
and the actual empty member heap becomes the self-default word heap.

The general transport equalities are mathematical renaming results. They do
not assert a unit cost for arbitrary encoding functions. The algorithmic
member instance uses the concrete codec, and stored links remain encoded
words; no whole-heap recoding or function-valued payload is executed.

## Complete expected word work and remaining boundary

`PaperIndexedWordCost` applies the same retained-seed client theorem to all
four actual procedures. They have at most nine requests and 192 source
scalar words. Complete unnormalized uniform word mean is at most
`4194304 * samples width`; dividing by the positive sample count gives a
constant expected bound. The same theorem refines actual sum-address member
heap edits using the concrete codec. The deliberately loose constant is not
a latency or benchmark measurement.

Inputs are the old represented dictionary/heap, common semantic contents and
cursor, bounded endpoints/default, `2*bits+3 <= width`, and the numeric margin
`old_record_count + 9 < 2^(width-2)`. The next heaps, counters, loads, cursor,
word domains and costs are derived from execution. Layouts and successive
costs may be correlated under the ONE retained uniform affine seed. The mean
is unconditioned; clients cannot inspect hidden-seed timing or layout.

The global finite-history address/record margins and simultaneous modeled
storage are not established by this local result. Canonical default erasure
does not by itself prove whole-algorithm reclamation or peak space. Actual
owner guards/updates and recording/search/tree/graph/registration/cache caller
composition remain in the existing request-lift card. Component accounting,
ordinary BFS S05-S07 and final S08 retain their existing exits. Python,
interpreter, compiler, ABI, packaging and host-allocation proofs are excluded.

Acceptance uses the unchanged version-2 guarded auditor: source/object-hash
and import-closed cache reuse, strict changed-source compilation, exact full
statement/axiom output, and fresh kernel replay including imports and audit
roots. Frozen older receipts and source bytes retain their original meanings.

Acceptance: [attempt 06](evidence/indexedword_06/result.json), 485 modules / 2,659 declarations; 35 new declarations. All local card exits passed. No new whole-paper claim closure.
