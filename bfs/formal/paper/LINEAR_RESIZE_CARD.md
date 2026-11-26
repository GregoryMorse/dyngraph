# S04: one-bucket dynamic resizing

Claim anchors: `LEX:thm:complexity`, `LEX:complexity:probability`,
`LEX:prop:verify`, and the dictionary storage dependency of
`LEX:complexity:certificate_space`. This is mathematical pseudocode in the
standard word RAM, not Python, allocator, ABI or compiler verification.

The fixed-capacity dictionary result does not pay dynamic resizing. A
doubling rebuild would give an amortized result and cannot silently discharge
the manuscript's expected per-update statement. Use one-bucket linear hashing:
with cursor `(b,p)`, `Q=2^b`, `0<=p<Q`, there are `B=Q+p` heads. Their
addresses are `[B,2B)`. The next split retires head `B` and creates heads
`2B,2B+1`; the reverse merge retires those children and recreates their parent.
One live-entry change therefore needs at most one split or merge when
`B=max(1,live_count)`. The cursor advances/retreats through powers of two in
constant scalar work, rather than recomputing a logarithm.

Retain one uniform odd multiplier and one uniform word offset. Hash prefixes
are the high bits of the low-word affine product. Prove both the concrete
factor-two pair collision law and the exact uniform occupancy law needed for
the particular rebuilt bucket. The former law alone is insufficient for the
latter. Requests and semantic counts are independent of the hidden seed.
All means are unconditioned finite sums, not timing-conditioned guarantees.

This card's exit is the concrete cursor, locally executed split/merge,
representation preservation, complete loop charge and expected per-resize
work, plus the numeric one-change capacity policy. Use row permutations so
merging chains cannot assume a global insertion order. Head allocation,
clearing, retirement and chain reconstruction are charged at model level.
The live head count and transient records must be stated explicitly.

The subsequent composition must derive the count change from actual
dictionary replies, compose the same request and resize, and lift actual
histories and the full paper clients. It must not assume the resulting
dictionary invariant, desired total cost or scan multiplicity. Global finite
word/address encoding and whole algorithm space remain separate existing exits.
This local resize card cannot claim that full composition is already proved.

Use at most six submissions on this approach. Preserve first/final code-only
freezes and intermediate changed-source snapshots; compile the current closure,
check statement types and allowed axioms, and replay the fresh imported kernel
including audit roots under the existing .111 and local guards. No previous
receipt is relabeled; no new whole-claim closure follows from helper counts.

## Six-attempt endpoint and revised proof strategy

[The frozen review](LINEAR_RESIZE_SIX_ATTEMPT_REVIEW.json) records that the
first six submissions compiled the concrete affine probability and cursor
modules but did not accept the row-transfer dependency or the full card.
The revised bounded `linearrows` phase uses structural empty-filter proofs
and explicit head-write equations before composing row permutations. It
keeps every original program definition and theorem statement hash unchanged;
the validator checks those hashes. No existing full-paper exit is removed.
