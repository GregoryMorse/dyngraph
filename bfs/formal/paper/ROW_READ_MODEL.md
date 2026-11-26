# Stored row traversal, queries and post-edit reads

This is a necessary D1/S03/S04 dependency of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:extra:child_index`. It uses the existing
pointer/record RAM and retained-seed word dictionary. The [card](ROW_READ_CARD.md)
fixes the task; this component does not close the whole expected-update theorem.

## Pseudocode and primitive costs

`PaperRowReadWord.program` issues two actual dictionary requests: head and
cached count. Those replies feed `PaperRowReadNative.row`, which follows the
actual native next fields, filters optional handles, loads their payloads and
returns the vertices. Neither source rows nor ghost visit lists are executable
arguments. `touched` is a proof observer, not a runtime footprint allocation.

The native heap/payload functions describe record-RAM contents, as in
[the row-edit model](ROW_WORD_MODEL.md). They are not constant-time arbitrary
function evaluations, a copied heap or a dictionary word containing a heap.
Native next and payload field access, bounded scalar/control work and output
construction are charged explicitly. The cursor's former request markers are
charged as 64 native words each, not sent as fictitious dictionary requests.
The fixed 64-word wrapper charges cover key construction and dispatch; actual
dictionary internals are charged by the previously proved operation law.

`PaperRowQueryWord.program` implements membership, size, first and last using
one actual index/count/head request and the corresponding bounded native
loads. `PaperRowReadJoin.program` executes the actual row edit, passes its
returned native state into the reader and uses the same resulting dictionary.
There is no independent cheap procedure standing beside a scanning update.

## Derived invariants and bounds

The old linked-row model determines the actual head, cached count and payload
sequence. It derives traversal correctness and the stopping/fuel bound. The
old bounded-word fields derive every native next/payload load address and
output vertex bound; `fuel_word` separately proves the count-plus-one fits
the full machine word. No desired scan multiplicity, cost or next invariant
is a premise. The edit's correctness derives the intermediate row model and
post-word closure used by the composed reader.

Let `d` be the source row's actual returned degree. For the composed edit/read,
`d` is the **updated** degree, including when querying a different row.

| Actual client | Complete scalar words | Real dictionary calls | Full expected-cost constant |
| --- | ---: | ---: | ---: |
| Stored row read | <= 1,048,576 (d+1) | 2 | 2,097,152 (d+1) |
| Membership/size/first/last | <= 512 | 1 | 1,048,576 |
| Edit then stored row read | <= 2,097,152 (d+1) | <= 8 | 8,388,608 (d+1) |

The constants are conservative proof bounds, not measured latency. The full
means count native work and dictionary internals for the SAME reply-driven
execution. The Lean finite-sum notation multiplies the expected-cost column
by `PaperAffineHash.samples width`. Logical records, native input and cursor
are common to the seed family; existing physical dictionary states can be
correlated with their retained seed. No fresh independent layout is assumed.
The existing dictionary model supplies its actual load/resizing policy and
per-operation law. Global history/client conditioning is still a composition
obligation; this local theorem does not silently discharge it.

The reader preserves dictionary records and native state. The composed theorem
proves its output equals the new source row; `edited_neighbors_mean` further
instantiates the updated graph edge relation and duplicate-freeness for that
same execution. Its cost is not charged against an old degree or a supplied
visit counter.

## Local domains and remaining paper work

Local inputs include bounded old native fields and row/key labels, the word
width convention, dictionary record room (two, one or eight calls), and one
fresh-frontier margin for the edit. These are representation domains, not a
post-state or complexity assumption. D4 must derive them along the actual
finite history; this component does not assume that global instantiation done.

The load-address theorem concerns next/payload records and returned vertices.
Global fresh scratch/output allocation addresses and simultaneous temporary
list storage, migration and inactive-record lifetimes remain in D4. Traversal
materializes linear output/intermediate lists, so final live graph size alone
cannot prove the peak-space theorem. Mathematical reclamation/reuse remains
necessary; CPython allocation and garbage collection are outside the scope.

Remaining tree/scalar/visited/done clients, SAME active/all-entry composition,
global history domains/model space, corrected component accounting, ordinary
BFS S05-S07 and final S08 retain their existing exits. The seven whole-claim
closures and all prior accepted source bytes are preserved. No compiler,
interpreter, ABI, packaging or host-runtime proof requirement is introduced.
