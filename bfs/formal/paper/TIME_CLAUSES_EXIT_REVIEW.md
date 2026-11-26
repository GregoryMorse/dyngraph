# D3 time exit and exact claim correspondence

This review records the intended acceptance mapping. It closes nothing until
`TIME_CLAUSES_ACCEPTED.json` passes the source/type/axiom/kernel validator.
The pre-helper complete target and model remain byte-pinned in
`TIME_CLAUSES_TARGETS.json`. All 680 accepted dependency sources are unchanged.

| Existing obligation / paper clause | Checked statement or required source |
| --- | --- |
| S04.expectation / active suffix bound | `PaperTimeClausesMean.initialized_correct_mean` derives `PaperTimeClausesModel.CallTree` for the same initialized execution; its active measure is exactly s plus edited incoming/outgoing degree mass |
| Non-inert s>=1 and old positions | `PaperTimeClausesBounds.active_positive`, `prepared_order` and `step_bound`; guard, endpoint and valid old-order facts derive positivity and absorb dispatch constants |
| Inert constant time, even without a reachable tail | The inert measure is 1; the same CallTree bounds the actual raw call including registration, guard and both adjacency edits; no defined cutoff or active-segment hypothesis is needed for this branch |
| Registrations, including duplicates | `PaperTimeClausesHistory.registration_total` and `registration_mean` normalize the actual history program and its loop control to expected O(k) for a nonempty block; k=0 has O(1) setup |
| Each update O(n+m) | `PaperTimeClausesDegrees.row_masses`, `arcs_swap`, `volume_global` and `PaperTimeClausesBounds.global_bound` derive the count using the edited graph and enlarged universe |
| Initializer and finite history | `initial_volume` and the complete initialized theorem give expected O(n_initial+m_initial+sum of branch measures+1), preserving every original output/invariant/per-call/history conclusion |
| Hash law and quantifiers | Accepted actual affine separate-chaining/resizing and retained-seed proofs are dependencies of the same program; finite input/label/ADT conventions and fixed seed-independent logical actions remain explicit; later-call means are unconditional |
| S03.maintenance time correspondence | Reuse the actual indexed graph/list/tree, cut/fringe/correction/reclaim, deferred position, first-hit/reset, cleanup/boundary, registration and cache clients; no new primitive encoding is added |
| Pseudocode phase correspondence | Corrected private Algorithm Update computes the suffix before the tree/level pass, resets sparse marks by another outgoing-row traversal, cleans up unreachable vertices and then fills boundaries; replay front tests do not inspect deferred parent/level fields |

S04.expectation's time result can be accepted independently of S04.space.
The whole `LEX:thm:complexity` also contains a simultaneous certificate-space
clause, so this packet alone does not close that entire paper theorem.
S03.maintenance still has mathematical record ownership/reclamation/reuse to
reconcile with D4 space. S01.model retains its final space-measure reconciliation.
These are the original paper obligations, not a Python allocator or ABI gate.

Corrected components, ordinary BFS S05-S07 and final S08 remain. Earlier
receipts, the seven whole-claim closures and refuted original assertions retain
their original scope. No runtime implementation or benchmark has changed.
