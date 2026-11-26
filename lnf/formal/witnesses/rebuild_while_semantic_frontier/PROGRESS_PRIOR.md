# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn84, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildPrepare_rootListFrame: actual visited insertion, interval/reverse writes and native cursor allocation preserve private8 source-list contents; actual maintained history preserves ownership.

Closed sourceRebuildScan_rootListFrame: actual scan induction preserves source-list through private11 iterator advancement, real/virtual tree mutation, parent/child tuple pushes and exit timestamp writes. Original role guards separate list from modified arrays.

Exact finite dependency: sourceRebuildWhile_semanticFrontier needs source-list contents in every recursive state to decode root children and type native scans. Prior branches established frontiers/semantic row shape, but did not carry this list across whole descent/exit.

Domain: BEFORE maintained storage, private8 typed list and actual native preparation. Scan adds private2 stack, private11 typed cursor and successor field. Fixed-vertex scope. No unchanged-state/desired AFTER list/frame/SourceOuterMemory premise.

Acceptance met for root-list transport. Lean4.35.0-rc3 first focused pass: 1 compiled/457 exact cache hits. Log/SHA archived witnesses/rebuild_root_list_frames. Role8 proof reuses audited role11 steps without modifying predecessors; recursive binding preserves original sources/templates.

Controller boundary 8ef0172526de: 1192 sources/9156 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Two new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildWhile_semanticFrontier: induct actual while; executed pop/unpack preserves graph/list/visited and decodes semantic row. Fresh real/root or resume yields active frontier; scan frontier/shape joined by row uniqueness. Carry root-list frames and maintained history into tail. Then setup/caller binding and whole real-row coverage.

Residual: while frontier/whole coverage; Jungle/parent/clock; caller/sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
