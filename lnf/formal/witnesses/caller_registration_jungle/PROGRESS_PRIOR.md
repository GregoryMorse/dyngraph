# Current proof state — 2026-10-17

Goal active/incomplete; R01 turn209; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceCallerInsertionRegisterLoop_registrationIntervalOrder derives native strict real-row intervals, pairwise sibling disjointness and enclosing virtual-root bounds through the actual guarded loop, including present-label branches. sourceRedSeqStateRegistration_registrationIntervalOrder derives the strengthened invariant from actual construction. Existing row, parent, child-value and reverse-shape clauses are retained; no desired AFTER payload or SourceOuterMemory premise.

Exact domain: Actual native root constructor with nonzero root, fresh guarded registration for nonzero labels and repeated labels taking the present branch. Six native snapshot reads and their exact registration domains are preserved alongside the derived order. Every nonvirtual row lies strictly inside the virtual interval; distinct nonvirtual rows are strictly disjoint. These are constructor/registration facts for building the fixed-vertex edge-update model, not arbitrary mixed edge histories or graph DFS-validity.

Acceptance met for native registration interval ordering. Lean4.35.0-rc3 passed: one changed module, all logs/SHA and exact cache counts retained. Ten roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.

Controller boundary 63e864c18dfe verified 1431 sources/9827 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: Whole D3 and snapshot_binding remain partial. Next sourceRegistrationIntervals_jungle: use derived natural clock rows, strict disjointness and registration parent-star shape to construct Jungle and prove its parent/pre/post correspondence on the live caller layout. Then compose actual non-adopting insertion field preservation. Shared rejection caller/graph rollback and accepted mixed histories remain. Snapshot binding stays next; D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.
