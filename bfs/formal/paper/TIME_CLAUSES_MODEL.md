# Literal paper time clauses on the initialized execution

This is D3 deliverable 4, a dependency of S01.model, S03.maintenance and
S04.expectation. Claim anchors: `LEX:thm:complexity`,
`LEX:complexity:probability`, `LEX:lem:noop`, registrations and mixed histories.
The target is frozen in `TIME_CLAUSES_TARGETS.json` before supporting proofs.
It preserves every conclusion of the accepted initialized-domain theorem.
Diagnostic compilation alone supplies no acceptance or closure credit.

`PaperTimeClausesModel.measure` is 1 for a registration or inert arc call.
For an active call it is exactly the length of the old-unpopped vertex list,
including newly registered endpoints, plus its edited outgoing and incoming
row lengths. Old positions define the retained prefix; registration preserves
the entire old global-order value. The guard reads the old arc status and
positions. These definitions measure an existing execution; they do not
supply an algorithm budget as an input assumption.

The bound proof derives active-suffix nonemptiness from the old valid model,
the actual guard and changed endpoints. This absorbs the two constant dispatch
units. Directed adjacency identities count each arc once in each orientation;
the incoming/outgoing mass equality is proved by finite double-counting, not
by an assumption that scans cost n+m. Thus every literal per-call suffix bound
also has a bound in the edited graph's n+m. Initialization uses the input
graph's n+m. Registration lists may contain duplicates.
`PaperTimeClausesHistory.run_mean` prices the actual recursive history program,
including its end test and loop-control words. `registration_total` computes
the measure of a registration block as its literal list length;
`registration_mean` gives expected O(k) for the actual nonempty block program.

The initialized theorem retains actual returned-state representation,
invariants, the same existing mathematical Run and its original every-call
expectation. The additional CallTree normalizes each of those actual calls;
its schedule is the existing Run's proof-only typed presentation. The history
sum is the sum of those branch-exact measures. The retained seed is chosen
once from the finite uniform affine family. Inputs and logical states are
common across seeds; expectations are unconditional, including at later calls.
No bound conditioned on observed hashes, costs or previous layouts is claimed.
Finite words are derived by the accepted input-domain result.

The unchanged canonical driver audits source hashes, exact types, allowed
axioms and imported-kernel validity; its hardcoded negative semantic-coverage
flags confer no paper-level judgment. The separate target-aware acceptance
record may mark the corrected LexBFS time clauses proved only after that fresh
audit, with the original main target/model bytes checked. Neither those driver
defaults nor any old receipt is edited or relabelled. This scoped time claim
does not include ordinary BFS, simultaneous space or whole-paper completion.

The corrected private manuscript describes the same phase arrangement:
replay computes the suffix/order, then a first-hit pass performs tree/level
edits, a second traversal clears sparse scratch, unreachable cleanup runs,
and boundaries are filled from the computed levels. Replay reachability tests
depend only on the graph and prefix/popped membership, not deferred tree
writes. The three outgoing traversals are charged. Existing indexed-list,
graph, dictionary, fringe, head, reclamation, registration, cache and boundary
proofs are reused; no program, primitive law or Python benchmark changes.

Simultaneous certificate/model-record space, corrected component accounting,
ordinary BFS and final S08 reconciliation remain their own paper obligations.
No Python/interpreter/ABI/compiler/host-allocation proof gate is introduced.
