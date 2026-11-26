# Current proof state — 2026-10-12

Goal active/incomplete; reducible first; R01 turn96; manual pauses only. D3/snapshot_binding partial; UF witness reused; correction prepared/unapplied.

Closed sourceRebuildArrayMutation_treeRowDomain: existing typed child and parent dictionaries and parent attribute survive actual array mutation. No cursor/stack-owner premise needed for these row-domain observations.

Closed sourceRebuildNext_treeRowDomain and sourceRebuildExitClock_treeRowDomain: native cursor advancement or literal readonly branch; exit-slot array mutation followed by ownership-derived reverse dictionary frame. Supports native and sorted logical traversal modes.

Closed sourceRebuildScan_treeRowDomain: actual scan induction composes next, recursive skips, descended-child replacement/other-key preservation, and exhausted clock exit. Closed sourceRebuildPop_treeRowDomain and sourceRebuildWhile_treeRowDomain by actual pop and finite while induction through passed preparation and scan results.

Domain: BEFORE maintained backend storage and existing child-key/integer-parent row domain; actual next/exit/scan/pop/finite while. No desired AFTER reads, SourceOuterMemory, semantic certificate or unchanged-after premise. Conservation is derived; whole seed/pending/visited/caller provenance remains residual.

Acceptance met for this conservation dependency. Lean4.35.0-rc3 final focused pass: 1 compiled/476 exact cache hits. Initial receiver argument Nat corrected to Value.reference; two logs/SHA preserved in witnesses/rebuild_scan_tree_rows. Versioned binding passed unchanged 256MiB cap/default recursion. Six roots registered; no whole promotion.

Last verified boundary e0f433310d7e: 1208 sources/9205 roots. Prior controller capture failed on unsupported archived .log filenames: exact bytes now preserved as .log.md with updated hash names. Failure retained. Audited queue unchanged; new roots WIP pending trusted capture/controller audit.

Next sourceRebuildPrepare_visitedTreeRowDomain: BEFORE all visited rows plus current pending-node row and actual preparation imply AFTER visited rows. Use exact sourceRebuildEnterClock_visitedMembership expansion, transporting prior and new node domains. Then actual scan preserves visited membership while descent establishes pending child row; pending-domain induction plus actual seed/root derive whole caller row domains.

Residual: caller/visited child-parent domains; clock order/reverse exactness; Jungle/parent/clock correspondence; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
