# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn137; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Two roots preserve reverse parent-to-child incidence through actual rebuild descent and native scan, jointly with existing constructed-key frontier, child-parent consistency and unique rows. Descent composes executed fresh-node/edge writes and both tuple pushes. Scan derives child freshness from the false visited guard; skip and exhaustion use native tree/set/clock frames. Shared final views are identified by actual dictionary and array reads.

Exact domain: Finite SourceRebuildDescendRun starts with BEFORE reverse incidence, fresh child keys, indexed ownership and native row contents. Finite SourceRebuildScanRun uses the existing actual cursor, visited set, pending stack, initialized/constructed-key frontier and consistency/uniqueness premises, plus BEFORE reverse incidence. Final row data and reverse incidence are conclusions; no desired AFTER invariant, SourceOuterMemory or semantic Jungle premise.

Acceptance met for actual descent and all native scan constructors. Focused Lean4.35.0-rc3 passed the changed target; passing log/SHA retained. Two roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary 902c7bd635d0 verified 1277 sources/9425 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildSeed_parentChildReverse: derive the empty/root seed base from actual constructor payloads. Then sourceRebuildPrepare_parentChildReverse and while/whole-rebuild propagation compose the proved joint scan result, before caller interpretation. Jungle/clock correspondence, timestamp ordering, acyclicity, sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
