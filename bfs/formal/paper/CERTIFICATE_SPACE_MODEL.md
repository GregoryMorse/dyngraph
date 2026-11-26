# D4: resident certificate layout and dictionary storage

Claims: `LEX:lem:size`, `LEX:complexity:certificate_space`.
Existing obligations: S01.model, S03.maintenance, S04.space. This is a
necessary part of D4, not an additional major obligation or full-space exit.

The model and five complete theorem headers were frozen before supporting
proofs in `CERTIFICATE_SPACE_TARGETS.json`. The initialized theorem preserves
every accepted correctness, invariant, time and node-peak conclusion from
`PaperCertificatePeakMean.initialized_correct_mean`.

## Derived resident counts

`Resident` is a conclusion. Its fields are derived from the old maintained
`OrderCore.Model`, root/universe well-formedness and graph closure:

- Every present vertex-owner key belongs to the registered universe.
- Every present completed-vertex key belongs to that universe.
- Every present cell-map key is below the actual next-slot counter.
- The actual represented leaf payloads are a permutation of the universe.
- The complete cell-map support has at most as many keys as actual present
  certificate nodes, including empty recorded miss leaves.
- The actual certificate-node bound remains `2 graphSize + 3`.

The proof uses the exact owner/cell/done representation laws and the existing
heap footprint. It does not postulate absence of additional keys or a future
ownership invariant. `cellKeys` enumerates only for proof; its range does not
allocate a dense array or run in an update.

The selected standard resident layout counts seven-word node payloads,
cell/member/outer link records, node/cell/owner/done/member indices, scalar
fields and a per-registered-vertex member/residue allowance. `words` is a
conservative layout envelope, bounded by `64 graphSize + 128` at every
boundary of the SAME initialized history. It is not a claim that every
inactive value in an old total-function encoding has been erased. Realizing
and preserving ownership of this layout during all calls is part of the
remaining operational space composition.

## Dictionary law, including migration

This reuses the existing resizing dictionary, not a new implementation.
Its proved `Model` has actual entry count equal to logical key count and
cursor capacity `max 1 count`. A histogram proof shows that the sum of all
represented bucket lengths equals that count; buckets outside the finite
head range are empty. The room hypothesis is the existing finite-word hash
domain condition, not a cost or storage budget.

Three words per chained key/value/link entry, up to two head words per
cursor capacity, and three scalar words give at most `5 keys + 5` resident
words. The bound holds for every hash seed, without expectation.

`partitionFrames` and `appendFrames` observe the arguments, returned output
lengths and explicit algorithmic continuation frames of the ACTUAL
`PaperLinearResize.partition` and `append` recursion. These ghost lists are
not runtime allocations. Source-frame counts describe a standard RAM stack,
not Lean's evaluator or a host compiler stack. The proof derives the sum of
live frame and output lengths from input row length. `splitPoints` and
`mergePoints` include the old dictionary, conservative migration-head overlap,
frame words and partial output words. Every point is at most `16 keys + 32`.
The proof counts retained old chains and new partial outputs simultaneously.

## Remaining full-space obligation

These theorems establish resident map/payload counts and lawful standard
dictionary resident/split/merge storage. They are not a space theorem for
every lower-level raw-bank encoding or the shipped Python implementation.
Existing lower-level proofs create no additional completion gates.

Full S04.space still requires ownership and temporary lifetimes through the
whole initialized algorithm: reconstruction groups, ancestor memo/walks,
drained/held/seeded member structures, reset lists, initialization, registration,
normalization and all entry phases. Include dictionary request/repair
composition wherever it participates in those phases. Derive occupied-key
counts and release points; do not assume total O(n+m), silently discard
retained records, or substitute an expected time bound for peak space.

Combine that operational result with the accepted node peak and resident
layout on the SAME calls before closing S04.space. Whole-paper verification,
ordinary BFS and the other existing exits remain open.
