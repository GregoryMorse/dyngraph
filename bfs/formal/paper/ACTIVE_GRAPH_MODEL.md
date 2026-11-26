# Complete active graph client: model and statement map

This card belongs to S01.model / S03.cost / S03.maintenance. Its paper anchors
are `LEX:thm:complexity`, `LEX:lem:aux`, `LEX:extra:child_index`,
`LEX:extra:cache` and `LEX:extra:reclamation`. It composes the already checked
stored certificate update with the actual surrounding active graph procedure.
The acceptance receipt is recorded separately in `current_evidence.json`.

## Same procedure, correctness and counted work

`PaperActiveGraph.update_refines` universally identifies the entire returned
suffix, graph state and deletion stream with `CircularRawUpdate.update`.
`PaperActiveCache.update_refines` identifies the corresponding cached result
with `PaperCachedRepair.update`. These refinements do not require the desired
output, a new invariant, a guessed suffix or a total-cost contract.

`PaperActiveGraph.correct_client_bound` derives the complete new graph model,
rooted replay-valid order, certificate-node bound and exact deletion stream
from the old joint model and valid graph/adjacency inputs. Its full word/request
volume is at most `2251799813685248*(s+D_out,new+D_in,new)`.
`PaperActiveCache.correct_client_bound` derives the complete new cached model
for the same update, with volume at most
`36028797018963968*(s+D_out,new+D_in,new)`.
The constants are deliberately loose normalization allowances; they are not
claims about measured latency or optimal constants.

| Actual variable work | Costed modules |
| --- | --- |
| Linked suffix, partition and residue enumeration, filtering and concatenation | `PaperActiveRead`, `PaperActiveOrder` |
| Cut/append global order, deferred positions, rank replacement, actual new-list count | `PaperActiveOrder`, `PaperActiveCore`, `PaperOuterModel` |
| Stored memoized fringe, four-case correction and resumed search | Existing `PaperStoredComposition` dependency |
| Nested indexed child-list read/update and closed pointer edits | `PaperChildIndex` with existing `PaperPointerOps` |
| Parent/root/level/node/edge edits and predecessor head scans | `PaperTreeEdits`, `PaperTreeHeads` |
| Actual first-hit adjacency loops and represented visited flags | `PaperFirstHit` |
| Scratch-array clearing, bucket fill/collection, computed deletion cleanup and position erasure | `PaperBucketProgram` |
| Boundary trimming, reserved-root restoration and suffix stitching | `PaperBoundaryProgram` |
| Full active graph composition and cache ascent/descent/normalization | `PaperActiveGraph`, `PaperActiveCache` |

Every loop has universal exact-result normalization against its original
selected counter before any suffix bound is reused. The old graph invariant
then discharges those counters. Fuel is explicit and finite. The actual
deletion order is computed by the bucket program, not supplied by a caller.

## Primitive correspondence

The client meter separates bounded scalar/control/record/array words from
plain indexed dictionary requests. Function stores denote indexed ADTs and
shared row handles in the computational model. They do not mean evaluating
chains of host-language closures or copying entire maps.

`PaperChildIndex.index_request_counts` proves a nested owner/vertex lookup
uses two plain requests, and its update uses three (one row lookup and two
assignments). Fixed-owner child lists execute the already checked pointer
programs. Parent/root and level views have explicit bounded realizations.
`PaperActiveCore.rank_visited_represents`, `PaperActiveGraph.visited_represents`
and `PaperFirstHit.run_represents` derive the marked-set/prefix views used by
the real continuation and cleanup. No retained-prefix copy is needed.
`PaperOuterModel.lift` conservatively substitutes bounded word/request macros
for the outer logical requests; dictionary internal time is still excluded.

## Exact remaining boundaries

This is the complete **active** client composition. It does not yet compose
the operation costs of automatic initialization, isolated endpoint registration,
membership/inert dispatch or mathematical graph/adjacency edits into the
all-entry growing pipeline. Their correctness is already established in the
existing growing-history development.

The expected-time theorem additionally needs the standard dictionary law and
its exact seed/client and per-call versus amortized quantifiers. Counting
requests does not prove that law. Global finite-word/address ranges and
simultaneous modeled space also remain open. Inactive link/index records and
monotone logical handles must be reclaimed or bounded; live certificate size
alone is insufficient. These are mathematical representation obligations,
not Python allocation, interpreter, ABI or compiler verification.

This card supplies paper subclauses and necessary dependencies, not a seventh
whole-claim closure. The six prior immutable closure receipts remain unchanged.
Corrected component discovery/registry/rebuilding, ordinary BFS S05-S07 and
the final S08 reconciliation remain separate named exits.
