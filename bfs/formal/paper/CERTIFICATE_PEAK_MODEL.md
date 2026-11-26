# Certificate node-heap peak: D4 dependency

Paper anchors: `LEX:lem:size`, `LEX:complexity:certificate_space` and
`LEX:extra:reclamation`. Existing obligations: S04.space, the ownership part
of S03.maintenance and S01.model's mathematical space measure. This packet
does not add an obligation or complete any of those three obligations.

The target is frozen in `CERTIFICATE_PEAK_TARGETS.json`. The program and
model bytes were frozen before supporting proofs. All three final theorem
headers remain unchanged; the initialized theorem retains every conclusion
of `PaperTimeClausesMean.initialized_correct_mean`.

## Measure and algorithm correspondence

`Snapshot.heap` is the actual mathematical certificate heap. `nodes` counts
every present record below `limit`; `bounded` proves no present record lies
outside that range. Detached records count too. A counter's magnitude does
not allocate a dense array. The selected standard model stores occupied
records sparsely; no claim about Python allocation follows.

`PaperCertificatePeakProgram` is a ghost observation of the existing source
procedures. It does not execute a snapshot list in the algorithm. It exposes
every heap write of `CertificateRecord.fork`, replacement, recursive clear,
collapse, grouped recordings, boundary repair and resumed search. The limit
reserves two fresh handles during a fork so the first child write is counted
before the source updates its counter. It is an enumeration bound only.
Partition seeding, row splicing and global-order replacement leave this heap
unchanged. Their other stores are outside this packet's measure.

| Final theorem | Conclusion |
| --- | --- |
| `PaperCertificatePeakMean.stored_update_peak` | At every observed cut/correct/resume point, the heap is bounded and contains at most old nodes + returned nodes + 2 records. The only representation input is the actual old supported certificate. |
| `PaperCertificatePeakMean.order_update_peak` | The actual stored update used by the order maintainer has peak at most `2 graphSize(old) + 2 graphSize(new) + 8`, derived from the maintained model and actual output. |
| `PaperCertificatePeakMean.initialized_correct_mean` | Preserves all accepted initialized correctness/invariant/time conclusions; adds the initializer node peak `2 graphSize + 3` and the certificate boundary bound at every state of that same initialized schedule. |

The proof reuses `CertificateMachine.Model.footprint`, whose `Exact` law
already identifies every present heap record with a shape handle. It does
not assume a new no-garbage invariant. Recursive reclamation only deletes;
collapse restores a previously present target. Boundary repair performs at
most one fork and adds at most two records. Subsequent recording preserves
presence, so every intermediate recording heap is contained in the returned
heap. Existing recorded replay and certificate-size results bound both ends.

## Exact remaining space exit

This is **node-heap space**, not the complete certificate word-space claim.
Before closing S04.space, derive the simultaneous counts and lifetimes of
leaf members, maps, fringe groups, marks/reset/walk scratch and any other
records included in the manuscript's certificate measure. Include the
remaining registration, normalization and entry phases, not merely their
returned ownership boundaries. Use justified standard list/dictionary
storage laws with explicit occupied-key counts and migration overlap.

Unused backend fields retaining inactive payloads are not silently counted
as empty. Proving a second concrete encoding, interpreter behavior, ABI,
compiler output or host allocation is not a paper-completion requirement.
Neither a supplied desired total-space contract nor the time theorem alone
discharges this remaining space exit.

## Evidence policy

Diagnostic compilation gives no acceptance credit. The canonical unchanged
request-v2 auditor must check source hashes, exact statement types, allowed
axioms and a fresh imported-kernel replay under Lean 4.35.0-rc3, with the
existing 8 GB server cap and no swap. The numbered six-attempt review and
all frozen failed sources remain recoverable. No old pass is relabelled.
