# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn122; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: One induction on actual native scan jointly derives the concrete resulting pending stack and exact child/parent native row frontier. Exhaustion leaves earlier initialized visited rows with no pending child. Descent uses its false visited guard to derive freshness and appends a visited initialized parent followed by the sole unvisited None child. Final child/parent views, native visited contents, equal row key domains and pending key agree with those actual rows. One root; no desired AFTER frontier/stack premise.

Exact domain: Actual finite native-mode SourceRebuildScanRun with BEFORE maintained storage, partial row views/types, closed constructed-key frontier, equal child/parent keys, concrete pending stack whose earlier rows are initialized/visited, actual owned typed cursor and native visited contents including root and active node. No SourceOuterMemory, child absence premise or assumed whole-run certificate. Sorted scan frontier proof remains preserved separately.

Acceptance met for joint actual scan/stack frontier. Focused Lean4.35.0-rc3 passed one target, 1 compiled/452 cache hits, attempt2; attempt1 needed current-state binders. Both logs/SHA retained; one root/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary b7e70e89ccd7 verified 1246 sources/9368 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildWhile_constructedKeys: compose the joint scan/stack result with actual pop/preparation by induction on actual while, seeded by constructor/root tuple. Derive root/source row existence from frontier and popped-row provenance; preserve native root_succ array type through actual operations as the finite necessary dependency of next-iteration reads. Then derive whole construction freshness and child/parent consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal order, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
