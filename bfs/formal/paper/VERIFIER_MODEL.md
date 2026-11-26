# Verifier word/request accounting and accepted-certificate recoveries

This is a necessary dependency of `LEX:prop:verify`, shared with
`LEX:thm:complexity` under `S01.model`, `S02.interfaces` and `S03.cost`.
It does not close the entire verifier-time proposition. The canonical
recording procedure and dictionary-internal expected time remain separate,
explicitly open dependencies.

Subsequent progress: [recording attempt 05](RECORDING_MODEL.md) closes the
canonical-recording client cost and composes the full verifier. The body below
records verifier-04's original surrounding-work scope. Dictionary-internal
expectation remains open; the earlier receipt is not relabelled.

## Checked procedures and machine model

`PaperVerifierCompare`, `PaperVerifierMaps`, `PaperVerifierCandidate` and
`PaperVerifierRecovery` are actual costed mathematical procedures. Their
values are proved equal to the existing corresponding procedures' complete
Boolean/output values. This includes malformed candidate IDs, key bags,
null-valued rest entries and residue multiplicities, not just successful
certificates. No correct output or total-cost contract is a caller hypothesis.

`PaperVerifierMeter.Result` records scalar/control/record `words` and actual
dictionary `requests`. `units = words + requests` treats each request as one
token to bound client work and request volume. It is **not expected time**.
Each dictionary get/set is an explicit request; extensional functions give
the mathematical dictionary semantics, not the cost of evaluating a nested
Lean/Python function. The map client never compares entire maps as a unit.

The standard record machine uses atomic word labels/handles, bounded scalar
tests/arithmetic, fixed-field tagged records, shared references and calls /
returns. Each fixed straight-line arm receives a conservative 64-word
allowance covering its pattern/tag tests, field accesses, scalar expressions,
record/list-node construction and call setup/return. All recursive work is
added, rather than hidden inside that allowance. The only comparisons of
vertex labels, map values or IDs are atomic word comparisons; this model
does not claim constant-time equality of arbitrary host objects or integers.
Nat and Option Nat map values here denote word handles/null values. Choose
the word width to hold all input fields, interval indices and fresh handles
for the finite call. The global dynamic-machine word/address theorem remains
open. Mathematical record allocation is counted; host allocation, garbage
collection, ABI and compiled code are outside the requested proof scope.
The cost counters are ghost accounting and are not required machine data.

There is no uncharged arbitrary payload callback. List emptiness tests inspect
only a tag. All member/key/row walks recurse on the actual finite list. The
direct `installCell` loop avoids a temporary mapped pair-list and is proved
extensionally equal to that installation stream. Candidate conversion shares
existing member/cache lists; it constructs only the output tree records.
Every loop is structural recursion, so no terminating run is assumed.

## Quantitative endpoints

Let W(h) be `TreeCompare.weight`: one per tree node plus stored member/cache
payload lengths. Let N=n+m+1. All bounds below are proved for the same returned
values, under the machine model above.

| Procedure | Proved word/request-unit allowance |
| --- | --- |
| Counted bag construction | `128*length + 64` |
| Bag consumption, including rejection | `128*input_length + 64` |
| Multiset comparison | `256*(left_length+right_length+1)` |
| Simultaneous event-tree comparison | `512*(W(left)+W(right))` |
| Complete supplied map check | `1024*(row_length+domain_length+1)` |
| Candidate ID validation | `2048*W(candidate)` |
| Construct expected leaf/rest maps | `512*W(candidate)` |
| Complete candidate cache/residue validation | `8192*(W(candidate)+n+order_length+supplied_map_rows+residue_length+1)` |
| Recover reachable order | `512*node_count`, with **zero dictionary requests** |
| One specified-time fringe query | `2048*W(candidate)`, with **zero dictionary requests** |

Order recovery uses a tail-accumulating mark collection and a vertex-field
mapping. A fringe query traverses the cut frontier, gathering each collapsed
subtree once. Its bound pays for copying the member payload into explicit
output. Rooted-star quadratic *total* output over all partitions remains
compatible with this single-query bound. No growing-list concatenation is
performed by these recovery procedures.

`PaperVerifierSurface.finish` consumes the actual `NamedVerifier.record`
result, converts and compares the candidate, and validates every supplied
cache. `same_acceptance` proves exact agreement with
`CandidateCertificate.check`. Its surrounding-work allowance is at most
`16384*(W(candidate)+W(recorded)+n+order_length+supplied_map_rows+residue_length+1)`.
The existing, freshly checked record-correctness theorem derives
`W(recorded) <= 3*n+2*m+3`; it is not assumed as a next-state contract.

Under the paper's promised candidate-size bounds
`W(candidate) <= K*N` and `supplied_map_rows+residue_length <= K*N`,
`acceptance_and_surrounding_budget` derives exact full acceptance and at most
`65536*(K+2)*N` surrounding word/request units. These are input-size promises,
not assumptions about the desired output, invariant or cost.

`checked_recoveries` starts with **successful acceptance of that same composed
procedure**, then derives its recovered order, every specified-time live
partition and the exact implicit slice hierarchy. It includes the complete
recovery allowances, zero dictionary requests for order/fringe, and the
previously checked `384*node_count` projection allowance. Thus these recovery
results are in the accepted-certificate pipeline, not adjacent helper claims
that still need an assumed correct candidate.

## The missing endpoint is shared static recording, then expectation

The meter above deliberately excludes `NamedVerifier.record` itself. That
procedure measures the graph, calls actual initialization and named stored
replay, then extracts the actual heap/member lists. Its semantics and selected
counts are checked, but those counters are not a complete word/request theorem.
Its remaining operation families are initialization/seeding, indexed focus,
pop, neighbor grouping/refinement, replay control and heap extraction. They
are the same indexed primitives already needed by S03 for the maintainer.
Prove their actual client costs once, then compose recording with `finish`.

The verifier's input order is replay-valid on exactly the reachable set, as
the manuscript explicitly assumes. Independent order recognition is not a
new requirement. Dictionary-internal expected time needs the standard
dictionary law and the same-program expectation lift; unit request counts
do not discharge it. Corrected component discovery/registry/rebuilding,
dynamic total costs, model space and ordinary BFS are unaffected open tasks.

## Evidence and unchanged scope

Verifier attempt 04 checks 398 source-bound modules / 2,150 theorem
declarations, including 39 new declarations in six new paper modules. All 42
paper modules compile afresh. The 356 unchanged migrated dependencies reuse
only the successful full-fresh interface baseline 01, with source hashes and
all three object hashes checked. Fresh imported-kernel replay includes both
generated type/axiom roots. Allowed axioms remain only `propext`,
`Classical.choice` and `Quot.sound`.

Attempts 01-03 stopped on base-case elaboration, strengthening the bag
allowance, map normalization / unused section variables, and a reserved
identifier. No statement or checker was weakened and no linter disabled.
First/final source ZIPs and intermediate changed-source text preserve every
input; no build caches or manuscript copies were retrieved. Earlier receipts
and the five accepted whole-claim closure records remain unchanged. This card
closes the named verifier subclauses/dependencies, not an additional whole
paper claim or an expected-time theorem.
