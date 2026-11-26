# Mathematical model of prepared boundary discovery

This D2 component serves `LEX:lem:correction`, `LEX:thm:complexity` and
`LEX:complexity:probability`. Acceptance requires the separate source-bound
receipt; this note alone is not proof evidence.

`PaperBoundaryQuery.query` executes the existing cell-map read and fixed-field
certificate reads. It searches the actual held rows for the head vertex,
checks the leaf's parent, reads the selected event, and reads the old slot
identifiers before any surgery. Every branch uses the values returned by the
reads. Each certificate-record read uses the already proved seven-field
primitive. This is reuse of an available operation law, not another encoding.

The row searches and payload reads use `PaperBoundaryRows.seek` and `get`.
Their recursive scans carry the existing scalar-word charges. The proof
derives their bounds from `BoundaryRows.seek_correct_cost` and
`get_correct_cost`; list membership and copying are not atomic callbacks.
The logical heap, shapes and record lists are proof witnesses, not scanned
runtime parameters of the request program.

The checked targets distinguish scalar work and dictionary requests. The
complete discovery program has at most 57 actual dictionary requests and
at most `32768 * (held member count + held row count + 1)` scalar words.
These are conservative counts, not a latency model or a claim that every
record read takes one request. Applying `PaperRequestMean.correct_mean`
gives the same program's retained-seed mean bound of
`33554432 * (held member count + held row count + 1)` in the established
unnormalized finite-sum convention. Both logical dictionaries are preserved;
paid dictionary control may change. The same seed and returned dictionary
states continue through the caller, with no independence assumption between
phases.

`PaperPreparedBoundary.prepareLocate` runs the accepted complete preparation
and feeds its returned banks and rows directly into discovery. OLD graph
replay and membership outside the retained prefix derive the active fragment,
event and slots. The pending-cut model and exact collection counters derive
all queried slot/leaf domains. In particular, map-pointer closure and row-key
closure are conclusions, not supplied future invariants. The procedure's
result agrees with that actual fragment and retains the pending rows, slot
counter and logical-record models.

The composed old-state room assumption is
`old records + 1024 * (s + later events + 1) < 2^(width-2)`.
The previously proved record-growth bound leaves the 57-query margin.
Existing old word/label/counter/slot domains and done-bank room remain
explicit. A global derivation of those domains and simultaneous mathematical
space is still D4. Preserved logical record lengths do not prove peak space.

The composed mean is bounded by
`4398046511104 * (s + later events + 1)` under that same finite-sum convention.
This is complete preparation followed by discovery and old-slot reading.
It does not yet include boundary row editing, subtree surgery, seeding,
certificate resumption or the whole active update. Those obligations remain
in the unchanged seventeen-obligation ledger. No Python, interpreter, ABI,
compiler, packaging or concrete runtime-allocation claim is made.
