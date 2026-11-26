# Mathematical model of complete boundary correction

This D2 packet serves `LEX:lem:correction`, `LEX:thm:correct`,
`LEX:thm:complexity`, `LEX:complexity:probability` and
`LEX:extra:reclamation`. Acceptance requires a source-bound receipt; this
description alone is not verification evidence.

`PaperBoundaryCorrectMean.correct` runs the accepted prepared discovery,
consumes its actual returned target/event/old-slot result, edits the held
lists, destructively collapses that fragment, optionally forks the saved root,
splices the actual rows in order and seeds them into the drained linked stores.
Every phase consumes its predecessor's returned bank and scalar registers.
The same hash seed persists throughout. The caller does not rediscover the
target or supply a precomputed corrected bank family.

No new storage encoding is introduced. The node fork, cell-map writes and
named-seed programs already have source-bound correctness and primitive laws.
The new proofs instantiate and compose those laws. The source interface for
prepared discovery is derived for the already accepted procedure, rather than
replacing it with a different implementation.

The four row-edit cases are the existing `PaperBoundaryRows.edit`. Its erase,
append and member scans carry the proved scalar charges. The old embedded
event has at most three certificate nodes; the existing collapse procedure's
actual executed work is bounded through that fact. Destruction and saved-root
restoration remain paid operations. The optional fork executes the existing
node-edit and two cell-map clients. Splicing reads the saved slot list and pays
for all examined/copied rows. Named seeding pays each actual row and member
insertion through its existing reply-driven program.

The final target starts from the OLD certificate-machine model, replay-valid
rooted order, valid graph edit and old dictionary models. It derives the active
boundary event and side, all intermediate models, counters and capacity
margins, the exact source correction, the corrected prefix history and its
equivalence to the edited graph's prefix replay. No desired final invariant,
terminating run, traversal budget, phase cost or total expected cost is a
premise. Source shapes and logical record lists are proof witnesses rather
than runtime scans.

The computational model is the existing costed word/pointer/list pseudocode
and proved retained-seed dictionary law. Scalar and actual dictionary work
remain distinct. Finite labels, encoded member/cell identifiers, cut time and
counter/address domains are explicit OLD-state hypotheses. In particular,
the final target requires room for two possible boundary nodes and the new
cell slots. The dictionary room assumption is
`old records + 8192 * (s + later events + 1) < 2^(width-2)`;
intermediate margins follow from proved growth and actual seed request counts.

The final expected-cost target is
`17592186044416 * (s + later events + 1)` in the existing unnormalized
finite-sum convention. The logical record-growth target is at most
`4096 * (s + later events + 1)`, and the done-record count does not grow.
These conservative constants do not describe latency or simultaneous peak
space. Global finite domains and simultaneous model storage remain D4.

This is the complete boundary correction phase, ending at the corrected
certificate and reseeded partition. Whole active-update expectation still
requires global order/rank/position composition, actual suffix-entry framing,
the accepted suffix/reset and later maintenance costs. D3 initialized histories,
corrected component accounting, ordinary BFS and final S08 reconciliation stay
in the unchanged seventeen-obligation ledger. Python/interpreter/ABI/compiler/
packaging/concrete runtime-allocation verification is excluded.
