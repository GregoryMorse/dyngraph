# Current proof state — local Claude continuation 2026-10-22

Local handoff (LOCAL_HANDOFF.md) in effect; no server/SSH/fetch/background jobs.

**Closed this turn:** registered `LNF.Reducible.DfsD3.sourceUfInsertionRestore_graphDictionaryFrame`
(module LNF.Reducible.SourceUfRestoreGraphFrames, source bytes identical to archived
SHA256 370371f8…b730c). Focused guarded local `verify_serial --target` PASS under Lean
4.35.0-rc3 (354 modules compiled, exit 0). Wired into LNF.lean, LNF/Audit.lean and the
claims.json row `red:inline:snapshot_binding` (stays partial). `inventory.py --render`
and `--check` pass; counts unchanged (reducible 21/31/8/16, irreducible 1/1/2/107).

**Also closed (second batch):** `sourceUfReject_restoreHelper_graphFrame` (module SourceUfRejectHelperGraphFrame): helper-entry premises derived from capture/registration/edge/DFS/dry/cleanup; graph dictionaries + row sets after the helper = registered pre-trial state. Focused PASS (355 modules). Kept as premises: trial-edge reads/had flags at registered state, non-role-5 target ownership.

**Third batch:** `sourceUfReject_preamble_graphFrame` (SourceUfRejectPreambleGraphFrame): preamble derives flags/reads; graph dictionaries + row memberships return to BEFORE after the whole reject history (fixed-vertex). Focused PASS (356 modules).

**Fourth batch:** `sourceUfReject_completeRestore` (SourceUfRejectCompleteRestore): single theorem — graph + DFS containers + loop storages/counters + DSU forest all restored vs BEFORE after the whole fixed-vertex UF reject history. Focused PASS (357 modules). Open premise: forestComplete (dict order-completeness), target non-role-5 ownership.

**NOT verified:** the full local audit (`verify_serial.py`) compiled 1494 modules then
FAILED at the final `LNF` root import: "failed to read file ...SourceWholeRebuildParentChildReverse.olean"
(file exists, 367 KB) with peak committed memory = the 1.25 GB cap. This is a local
resource blocker (whole-library import under the guard), not a mathematical failure.
Log: witnesses/baseline_20261018/local_full_audit_20261022_resource_blocked.log.
verification_report.json is still the historical 9974-root baseline (1495 sources);
the new root is unaudited until a full audit passes (server/CI; local SSH not authorized
by the handoff). Baseline copies in witnesses/baseline_20261018/.

**Residual:** recursive source binding (prior 256 MiB failure) pending; actual
preamble flags, self.succ/pred, reject dispatch/cleanup/helper/counter/return chronology,
original forest coverage/DSU role71, Jungle/graph/read/self/operand/semantic layout open.
Whole D3/snapshot_binding, rejection/fallback/rebuild, D1/D2, repair, totality, cost,
both papers incomplete.

**Next lemma:** join with the LNF-layer rejection restore (headers/types/counters; SourceLnfRejectionRestore) for the whole-client rejection_protocol, prove/derive dictionary order-completeness (forestComplete), then D1/D2.

**D1 scoping notes (2026-10-22, no Lean proof yet).** `dfs.do_inc_add_edge_dfs`/`insHybridDFS` (Yang et al. VLDB 2020 hybrid dynamic DFS): forward-cross (post(x)<pre(y)) insertion re-parents y under x, r=lca(x,y), window ci=[post(x),post(y)], graph search at ancestors of y, tree search elsewhere. Faithful model must reproduce (a) `Tree.remove_edge` semantics (detached child gets pred=virtual_root, stays in succ[virtual_root], not in root_succ) and (b) CPython list mutation during `for x in dfs_tree.succ[u]: remove_edge(u,x)` (skips alternate children). `check_dfs` in dfs.py compares to a DFS ordered by dfs_int (validity-equivalent). Randomized check evidence/dfs_insert_random_check.py: 10,500 multi-source insertion sequences (n=3..9) 0 failures — evidence only, not D1. Proof plan: nondeterministic abstract insertion program over (parent, pre/post, ci, visited), invariant on partial states, then refine iterative stack and list-mutation semantics; deletion hybrid similarly. D1/D2 remain OPEN (0 roots).

**D1 progress (2026-10-22):** LNF/DfsFramework.lean PASS (4 modules): Yang et al. Theorem 1 as `framework_no_forwardCross` over `FrameworkFacts` (+ `Configuration.ofFramework`); dfs_d1 open -> partial. Empirical check evidence/dfs_insert_framework_facts_check.py: for 16,209 actual adopting insertions (n=3..8) the facts hold with c0=old post(x), c1=FINAL ci[1] of dfs.py (outside timestamps kept, same window set, early pre kept, inside/old-outside/late-target edge conditions). So the program-level D1 obligation is exactly: show insHybridDFS establishes FrameworkFacts. Caveats found: the hybrid compares pre to the CURRENT (mutated) pre[t]; Tree.remove_edge at the virtual root only edits root_succ; root_succ stayed consistent in 80,704 random insertions (0 mismatches) so the exact code semantics must be modeled, not assumed. Next: abstract recursive insertion program with state invariant (visited/finished, ts, window), then iterative-stack refinement, then deletion (delHybridDFS/locateNextTrigger), D2 frames, heap-level refinement.

## 2026-10-22 — irreducible marking collapse (record/body identities)

- New modules `LNF/Irreducible/{MarkingCollapse,CollapseStages,CollapseHeaders,CollapseJungle}.lean`:
  executable and least-closure definitions of Definition `def:collapse`; fuel-bounded closure proved
  equal to the least set (`closureIter_fuel_exact`); simultaneous stage invariant (`Stage`,
  `HStage`, `stage_prefix`, `hstage_prefix`); `body_identity`, `record_identity_chain`,
  `irreducible_iff_configuration`, `body_header_characterization` for the repository
  `Configuration` (`Flow.Good` discharged by `ofConfiguration_good`).
- Ledger: irreducible `lem:recid`, `lem:body`, `body_header_characterization`,
  `records_stage_induction`, `record_absorption` -> verified (roots compiled and axiom-checked
  module-wise; integrated audit pending). `def:collapse` stays partial until laminarity.
- The identities hold without the no-forward-cross-edge condition: only interval laminarity,
  injective preorder, edges inside V and the tree-parent property are used.
