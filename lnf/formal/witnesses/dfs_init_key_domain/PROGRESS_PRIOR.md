# Current proof state — 2026-10-10

Goal active: both papers, reducible first; completion flags false. Whole D3/snapshot_binding partial. Audited UF rejection witness reused; correction prepared/unapplied.

Closed finite clause: sourceUfAddNode_keyCoverage composes complete-wrapper graph and DFS transitions to preserve key-domain coverage through actual registration. Child/interval domains equal graph keys union virtual0; successor/predecessor domains agree. BEFORE coverage is an invariant to establish from constructor/legal caller history, never desired AFTER coverage. Native graph/DFS/loop/makeSet/work operations included. Original init_dfs/do_dfs allocate virtual0 in DFS; plain graph/DFS domain equality would misstate actual caller scope and was corrected before proof acceptance.

BEFORE domain: maintained backend/successor and predecessor registry with separate dictionary addresses; parent/type receiver roles distinct from graph, child and interval dictionary roles; native lp attributes/forest read and forest owner72; stated virtual-root-aware domain invariant. Existing default DFS source-run scope remains explicit.

Focused Lean4.35.0-rc3 commit470d5ce passed: 1 compiled/305 exact cache hits. Three logs retained: initial unsolved simplification, domain refinement with the same key-substitution issue, then successful explicit transition rewrites before key case simplification. Byte-exact logs/SHA archived witnesses/uf_registration_key_coverage. One root/import/axiom print registered; UF_REGISTRATION_KEY_COVERAGE_SOURCE_BINDING.json preserves unchanged graph/DFS and caller predecessors. Queue refreshed from matching audited pre-edit ledger; metadata archived. New root WIP pending controller audit; whole statuses unchanged.

Next lemma sourceInitDfs_rowKeyDomain: SourceInitDfsRun implies child/interval lookups present iff key=0. Tactic: case initializeRun; apply sourceTreeConstructor_payloads, transport child dictionary with sourceInitClock_existingFrame; obtain sourceInitClock_payloads; unfold readSubscript/initIntervalEntries and split key=0. This establishes the literal seed, not the distinct UF constructor do_dfs path.

Residual: constructor/UF do_dfs/rebuild and complete caller/interleaved restore domain history; all17 Jungle/clock/root/current bindings and enabled callbacks; snapshot capture-registration, DFS/sweep/rebuild/shared rejection/cleanup and item/self ownership. Snapshot binding next, D1/D2/repair/caller/totality/native/physical/cost and final paper gates remain separate. Coverage does not prove Jungle/interval correctness.
