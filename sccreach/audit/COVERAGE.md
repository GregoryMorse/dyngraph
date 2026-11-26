# Coverage (R43)

Every claim has a terminal status; every erratum is confirmed or rejected. Generated from `claims.json` and `errata/errata.json` by R43.

## Claims

| Claim | Class | Status | Evidence |
|---|---|---|---|
| ABS-1 | COST | proved-corrected | `Complexity.Layered.deletion_not_linear`, `Complexity.Layered.removeEdgeFix_cost_lower`, `Complexity.addEdgeFix_cost_le`, `Complexity.addEdgeFix_cost_le_uf`, `Complexity.query_cost_rootArray`, `Complexity.removeEdgeFix_cost_le`, `Complexity.selfLoop_cost_const`, `UnionFind.unionFind_find_worst_linea |
| ABS-2 | PROVE | proved | `Dynamic.semantics_independent_of_choices` |
| ABS-3 | EMPIRICAL | audited | audit/EMPIRICAL_AUDIT.md [closure: audit/EMPIRICAL_AUDIT.md EXP-4/EXP-5 verdicts] |
| INT-1 | DEF | proved | `Digraph.edgeCount_le_sq` |
| INT-2 | CORRECT | proved-corrected | `Inv.query_correct`, `query_reflexive_reading_fails` |
| INT-3 | DEF | proved | `Digraph.condensation_acyclic`, `Digraph.sccOf_maximal` |
| INT-4 | CORRECT | proved-corrected | `Digraph.nontrivial_iff`, `Digraph.not_literallyTrivial` |
| INT-5 | PROVE | proved | `Digraph.condensation_acyclic`, `Digraph.sccOf_maximal` |
| INT-6 | PROVE | proved | `Inv.query_root_independent`, `Inv.scc_root_independent` |
| INT-7 | PROVE | proved | `Digraph.edgeCount_le_sq` |
| INT-8 | INFORMAL | classified-informal | rationale: performance judgement |
| INT-9 | INFORMAL | classified-informal | rationale: performance judgement; batching correctness in APB-* |
| INT-10 | CORRECT | proved | `Misc.insert_coarsens_scc`, `Misc.nontrivialSet_monotone`, `Misc.sccCount_antitone` |
| INT-11 | COST | proved-corrected | `Complexity.Layered.deletion_not_linear`, `Complexity.Layered.removeEdgeFix_cost_lower`, `Complexity.addEdgeFix_cost_le`, `Complexity.addEdgeFix_cost_le_uf`, `Complexity.query_cost_rootArray`, `Complexity.removeEdgeFix_cost_le`, `Complexity.selfLoop_cost_const`, `UnionFind.unionFind_find_worst_linea |
| INT-12 | INFORMAL | classified-informal | rationale: folklore performance statement (see E18 for the bound) |
| INT-13 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-1 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-2 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-3 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-4 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-5 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-6 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-7 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-8 | DEF | proved | `Misc.strongBridge_endpoints_same_scc` |
| REL-9 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-10 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-11 | COST | proved | `Complexity.Space.order_storage`, `Complexity.Space.reachStorage_le_sq` |
| REL-12 | CORRECT | audited | allSourcesClosure_correct, allSourcesClosure_cost (optional); wording via E18 [closure: audit-only, CITATION_AUDIT REL-12 / E18; optional DFS-closure formalization not done] |
| REL-13 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-14 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-15 | INFORMAL | classified-informal | rationale: survey generalization |
| REL-16 | PROVE | proved | `Misc.virtualRoot_trivial`, `Misc.withRoot_reaches`, `Misc.withRoot_sameSCC` |
| ALG-1 | PROVE | proved | `UnionFind.CState.abs_findC`, `UnionFind.CState.abs_unionComp`, `UnionFind.compress_spec`, `UnionFind.link_spec`, `UnionFind.reset_spec` |
| ALG-2 | INFORMAL | classified-informal | rationale: domain observation |
| ALG-3 | PROVE | proved | `Digraph.reaches_delete_loop`, `Digraph.reaches_insert_loop`, `Digraph.reaches_self_delete_loop_iff`, `Digraph.sameSCC_delete_loop` |
| ALG-4 | PROVE | proved | `Digraph.reaches_delete_of_reaches`, `Digraph.reaches_insert_sameSCC` |
| ALG-5 | PROVE | proved | `Digraph.scc_intact_iff` |
| ALG-6 | PROVE | proved | `Digraph.delete_cases`, `Digraph.insert_cases` |
| ALG-7 | CORRECT | audited | documented in RemoveEdgeFix (uses succ); errata note [closure: audit-only; E11 confirmed by transcription (progress/TRANSCRIPTION.md): lines 16 and 23 use succ] |
| ALG-8 | PROVE | proved | `Digraph.insert_changes_scc_iff` |
| ALG-9 | PROVE | proved | `Digraph.sameSCC_insert_merge` |
| ALG-10 | PROVE | proved | `Inv.query_root_independent`, `Inv.scc_root_independent` |
| ALG-11 | INFORMAL | classified-informal | rationale: design motivation (reach of S is uniform over S) |
| ALG-12 | PROVE | proved | `Digraph.sameSCC_subGraph_iff` |
| ALG-13 | PROVE | proved | `Digraph.reaches_insertEdge_iff` |
| ALG-14 | PROVE | proved | `Inv.candidate_exists`, `Inv.dfs_meets_selection_rule`, `exists_minimal`, `succ_first` |
| ALG-15 | INFORMAL | classified-informal | rationale: alternative not specified precisely enough to formalize |
| ALG-16 | DEF | proved | `Inv`, `State` |
| ALG-17 | PROVE | proved | `Complexity.enumerate_correct`, `Complexity.query_cost_rootArray` |
| ALG-18 | CORRECT | proved | `simpleOracle_good` |
| ALG-19 | DEF | proved | `Digraph.edgeCount_le_sq` |
| ALG-20 | PROVE | proved | `Digraph.scc_intact_iff` |
| A1-1 | PROVE | proved | `Inv.loop_nonroot`, `Inv.loop_root` |
| A1-2 | PROVE | proved | `Inv.same_scc` |
| A1-3 | PROVE | proved | `Inv.mergePhase_mid`, `Inv.merge_mem_iff`, `Inv.noMerge_mid`, `fold_spec` |
| A1-4 | PROVE | proved | `AddRun.correct`, `AddRun.exists`, `PI.wt_step_lt`, `prop_correct`, `prop_exists` |
| A1-5 | CORRECT | proved-corrected | `AddRun.fixed_visits_le`, `Complexity.Ladder.addEdgeLit_visits_exponential` |
| A1-6 | PROVE | proved | `AddRun.exists`, `PI.wt_step_lt`, `prop_exists` |
| A2-1 | PROVE | proved | `loopOther_inv`, `loopTrivial_inv`, `removeEdgeFix_correct` |
| A2-2 | PROVE | proved | `VSet.eq_of_card_eq_one`, `intact_inv` |
| A2-3 | CORRECT | proved | `RI.reach_new`, `RI.step`, `RebuildRun.correct`, `RebuildRun.exists`, `RebuildRun.literal_empty` |
| A2-4 | CORRECT | proved | `removeEdgeFix_correct`, `removeEdgeMin_not_inv`, `removeEdgeSeedNew_not_inv` |
| A2-5 | PROVE | proved | `SI.new_reach`, `SubRun.correct`, `SubRun.exists`, `nosplit_inv`, `removeEdgeFix_correct` |
| A2-6 | COST | proved | `Complexity.RebuildRun.cost_le`, `Complexity.SubRun.cost_le`, `Complexity.removeEdgeFix_cost_le` |
| A2-7 | PROVE | proved | `RebuildRun.exists`, `SubRun.exists`, `removeEdgeFix_exists`, `removeEdgeLit_stuck_of_split` |
| COR-1 | PROVE | proved | `Inv.loop_nonroot`, `Inv.loop_root`, `loopOther_inv`, `loopTrivial_inv` |
| COR-2 | COST | proved | `Complexity.addRun_selfLoop_cost`, `Complexity.removeRun_selfLoop_cost`, `Complexity.selfLoop_cost_const` |
| COR-3 | PROVE | proved | `Inv.rootEdge_acyclic` |
| COR-4 | PROVE | proved | `Dfs.dfs_reverse_postorder`, `Inv.dfs_meets_selection_rule` |
| COR-5 | CORRECT | proved | `AddRun.correct`, `removeEdgeFix_correct`, `removeEdgeLit_stuck_of_split` |
| COR-6 | CORRECT | proved-corrected | `AddRun.fixed_visits_le`, `Complexity.Ladder.addEdgeLit_visits_exponential` |
| COR-7 | COST | proved | `Complexity.RebuildRun.cost_le`, `Complexity.SubRun.cost_le`, `Complexity.removeEdgeFix_cost_le` |
| COR-8 | CORRECT | proved-corrected | `UnionFind.chain_depth`, `UnionFind.compress_depth_le_one`, `UnionFind.unionFind_find_worst_linear` |
| COR-9 | COST | proved | `Complexity.Ladder.addEdgeLit_visits_exponential`, `Complexity.addEdgeFix_cost_le`, `Complexity.addEdgeFix_cost_le_uf`, `Complexity.prop_fixed_cost` |
| COR-10 | INFORMAL | classified-informal | rationale: performance expectation |
| COR-11 | COST | proved | `Complexity.closureCost_single`, `Complexity.removeEdgeFix_intact_cost_le` |
| COR-12 | CORRECT | proved-corrected | `Complexity.Layered.deletion_not_linear`, `Complexity.Layered.removeEdgeFix_cost_lower`, `Complexity.removeEdgeFix_cost_le` |
| COR-13 | INFORMAL | classified-informal | rationale: performance judgement; correctness is oracle-parametric (R25) |
| COR-14 | PROVE | proved | `Complexity.RebuildRun.cost_le`, `Complexity.SubRun.cost_le`, `Complexity.removeEdgeFix_cost_le` |
| COR-15 | CORRECT | proved-corrected | `Complexity.Layered.deletion_not_linear`, `Complexity.Layered.removeEdgeFix_cost_lower`, `Complexity.removeEdgeFix_cost_le` |
| COR-16 | INFORMAL | classified-informal | rationale: heuristic |
| COR-17 | INFORMAL | classified-informal | rationale: reflected in the cost model (R32) |
| COR-18 | INFORMAL | classified-informal | rationale: probabilistic/practical; see E17 for the deterministic monotonicity |
| COR-19 | COST | proved | `Complexity.Halves.deletion_flips`, `Complexity.Halves.insertion_flips` |
| COR-20 | COST | proved | `Complexity.Space.members_total_eq_n`, `Complexity.Space.reachStorage_le_sq`, `Complexity.Space.reachStorage_le_tri` |
| COR-21 | INFORMAL | classified-informal | rationale: engineering judgement |
| COR-22 | CORRECT | proved-corrected | `Complexity.Space.lless_storage`, `Complexity.Space.order_storage`, `Complexity.Space.reachStorage_le_tri`, `Complexity.Space.tournament_not_maximizer`, `Complexity.Space.tournament_storage` |
| COR-23 | INFORMAL | classified-informal | rationale: performance judgement |
| COR-24 | INFORMAL | classified-informal | rationale: implementation background (cost model abstracts it, R32) |
| COR-25 | PROVE | proved | `Complexity.Space.diff_unionList_eq` |
| COR-26 | COST | classified-informal | reverseIndex_delta_eq (optional) [closure: not formalized; recorded in the E16 note] |
| COR-27 | INFORMAL | classified-informal | rationale: normative statement (see E18 on offline closure cost) |
| COR-28 | PROVE | proved | `Digraph.dag_edgeCount_le`, `Digraph.tournament_edgeCount` |
| COR-29 | INFORMAL | classified-informal | rationale: context discussion |
| EXP-1 | EMPIRICAL | audited | audit/EMPIRICAL_AUDIT.md (implementation is iterative; self-loop support) |
| EXP-2 | EMPIRICAL | audited | audit/EMPIRICAL_AUDIT.md; implementation divergence E13 |
| EXP-3 | EMPIRICAL | audited | audit: counts in cfgs/ |
| EXP-4 | EMPIRICAL | audited | audit: check against embedded tables |
| EXP-5 | EMPIRICAL | audited | audit: fit on embedded tables (descriptive only) |
| EXP-6 | INFORMAL | classified-informal | rationale: interpretation of measurements |
| CON-1 | INFORMAL | classified-informal | rationale: outlook |
| APA-1 | EXAMPLE | proved | `Appendix.ExampleA.fig2State_inv`, `Appendix.ExampleA.fig2_labels` |
| APA-2 | EXAMPLE | proved-corrected | `Appendix.ExampleA.add_example`, `Appendix.ExampleA.fig3State_inv`, `Appendix.ExampleA.fig3_edge_list`, `Appendix.ExampleA.fig3_labels` |
| APA-3 | CORRECT | proved | `Appendix.ExampleA.ignored_components`, `Appendix.ExampleA.merge_test` |
| APA-4 | EXAMPLE | proved | `Appendix.ExampleA.add_changes_rows`, `Appendix.ExampleA.add_example` |
| APA-5 | EXAMPLE | proved | `Appendix.ExampleA.delete_example`, `Appendix.ExampleA.fig4_oracle` |
| APA-6 | CORRECT | proved-corrected | `Appendix.ExampleA.component9`, `Appendix.ExampleA.delete_example` |
| APA-7 | CORRECT | proved-corrected | `Appendix.ExampleA.delete_example`, `Appendix.ExampleA.literal_stuck` |
| APB-1 | INFORMAL | classified-informal | rationale: design goal, not a claim about a specified algorithm |
| APB-2 | PROVE | proved | `Appendix.BatchInsert.batchInsert_filter_sound` |
| APB-3 | INFORMAL | classified-informal | rationale: engineering choice (correct by A1/A2 theorems) |
| APB-4 | CORRECT | proved | `Appendix.BatchDelete.batchDelete_filter_sound_post_batch`, `Appendix.BatchDelete.batchDelete_perEdge_filter_unsound`, `Appendix.BatchDelete.selfloop_deletion_matters` |
| APB-5 | INFORMAL | classified-informal | rationale: design statement |
| APB-6 | PROVE | proved | `Appendix.BatchInsert.condensation_insert_commutes`, `Appendix.BatchInsert.condensation_sameSCC` |
| APB-7 | PROVE | proved | `Appendix.BatchInsert.batchInsert_merge_local` |
| APB-8 | PROVE | proved | `Appendix.BatchDelete.batchDelete_untouched_scc_stays_strong` |
| APB-9 | PROVE | proved | `Appendix.BatchDelete.batchDelete_local`, `Appendix.BatchDelete.batchDelete_lost_local` |
| APB-10 | PROVE | proved | `Appendix.BatchInsert.stale_reach_misses_merge`, `Appendix.BatchInsert.updated_reach_detects` |
| APB-11 | INFORMAL | classified-informal | rationale: strategy not specified precisely |
| APB-12 | INFORMAL | classified-informal | rationale: tuning heuristic |
| APB-13 | CORRECT | proved | `Appendix.BatchDelete.batch_netting_invalid_counterexample`, `Appendix.BatchDelete.batch_netting_valid` |
| APC-1 | EMPIRICAL | audited | audit: generator semantics in graph.py |
| APC-2 | PROVE | proved | `Appendix.RandomGraphs.many_edges_has_nontrivial`, `Appendix.RandomGraphs.random_graph_nontrivial` |
| APC-3 | PROVE | proved | `Appendix.RandomGraphs.reverse_deletion_prefix_rooted`, `Appendix.RandomGraphs.reverse_deletion_step` |
| APC-4 | INFORMAL | classified-informal | rationale: experiment design |
| APC-5 | DEF | proved | `Appendix.RandomGraphs.connected_iff` |
| APC-6 | INFORMAL | classified-informal | rationale: sampling bias discussion |
| IMP-1 | PROVE | proved | `Dynamic.prefix_inv`, `Dynamic.run_exists`, `Dynamic.run_inv` |
| IMP-2 | PROVE | proved | `Dynamic.semantics_independent_of_choices`, `Inv.query_root_independent` |
| IMP-3 | EMPIRICAL | audited | differential test of sccreach.py vs offline (R04); optional Lean port X01-X04 |
| INT-14 | DEF | proved | `Cost.total`, `Digraph.edgeCount` |
| INT-15 | COST | proved | `Complexity.query_cost_rootArray` |
| INT-16 | INFORMAL | classified-informal | rationale: empirical characterization of CFGs |
| INT-17 | INFORMAL | classified-informal | rationale: summary of the algorithms; covered by A1-*/A2-* |
| REL-17 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-18 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-19 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-20 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-21 | CITED | audited | audit/CITATION_AUDIT.md |
| REL-22 | INFORMAL | classified-informal | rationale: speculation about an alternative design |
| REL-23 | INFORMAL | classified-informal | rationale: motivation; the precise storage statement is COR-20 |
| ALG-21 | PROVE | proved | `UnionFind.CState.abs_unmerge`, `UnionFind.reset_incomplete`, `UnionFind.reset_spec`, `UnionFind.scc_complete` |
| ALG-22 | INFORMAL | classified-informal | rationale: design judgement |
| ALG-23 | PROVE | proved | `Inv.query_correct` |
| ALG-24 | PROVE | proved | `SI.new_reach`, `nosplit_inv` |
| COR-30 | COST | proved | `Complexity.closureCost_single`, `Complexity.removeEdgeFix_intact_cost_le` |
| COR-31 | INFORMAL | classified-informal | rationale: performance judgement; the exact bound is COR-9 |
| COR-32 | INFORMAL | classified-informal | rationale: usage statement |
| EXP-7 | EMPIRICAL | audited | audit/EMPIRICAL_AUDIT.md |
| EXP-8 | EMPIRICAL | audited | audit/EMPIRICAL_AUDIT.md (rerun instructions and sanitized corpus) |
| CON-2 | INFORMAL | classified-informal | rationale: outlook |
| CON-3 | INFORMAL | classified-informal | rationale: claim of mutual assistance; the precise statements are ALG-8 and ALG-12 |
| APB-14 | INFORMAL | classified-informal | rationale: scope remark |
| APB-15 | INFORMAL | classified-informal | rationale: performance judgement |
| APB-16 | INFORMAL | classified-informal | rationale: ease-of-adaptation judgement; the precise statements are APB-8 and APB-9 |
| APC-7 | INFORMAL | classified-informal | rationale: experimental design remark |
| A2-8 | PROVE | proved | `intact_inv`, `removeEdgeFix_correct` |

## Errata

| Erratum | Status | Evidence |
|---|---|---|
| E01 | confirmed-lean | Lean: `RebuildRun.correct`, `RebuildRun.exists`, `RebuildRun.literal_empty`, `removeEdgeFix_correct`, `removeEdgeFix_exists`, `removeEdgeLit_stuck_of_split` ; python: evidence/R03/random_summary.json: the literal Algorithm 2 raises 'choice from an empty set' at line 13 on all 360 splitting deletions (and never elsewhere); evidence/R03/appendixA_replay.json (del_literal) |
| E02 | confirmed-lean | Lean: `RefuteEx.removeEdgeMin_example`, `removeEdgeFix_correct`, `removeEdgeMin_exists_split`, `removeEdgeMin_not_inv` ; python: evidence/R03/appendixA_replay.json (del_min): with line 13 repaired, deleting (5,3) from Figure 3 leaves reach of component 2 = {3,...,10}, so 3, 4 and 9 are still reported; 30 of 360 random splits are stale (random_summary.json, del=min) |
| E03 | confirmed-lean | Lean: `RefuteEx.removeEdgeSeedNew_example`, `SubRun.loses_own`, `removeEdgeFix_correct`, `removeEdgeSeedNew_not_inv` ; python: evidence/R03/appendixA_replay.json (del_seednew): seeding with the new sub-components makes reach of component 2 = {5,8,10} and loses the members of {5,6,7} from their own reach; 310 of 360 random splits are wrong (random_summary.json, del=seednew) |
| E04 | confirmed-lean | Lean: `AddRun.fixed_visits_le`, `Complexity.Ladder.addEdgeLit_visits_exponential` ; python: evidence/R03/visits_family.json: on the layered family with 4k+2 vertices a valid (LIFO) choice makes the printed Algorithm 1 visit 2^(k+1)-1 roots (k=8: 511 visits, 34 vertices); the root-based test visits each root once; with FIFO no blow-up occurs, so the bound is a worst case over valid choices; evidence/R05/F1_layered_visits.csv (k up to 12) |
| E05 | confirmed-lean | Lean: `Complexity.Layered.deletion_not_linear`, `Complexity.Layered.removeEdgeFix_cost_lower`, `Complexity.removeEdgeFix_cost_le` ; python: evidence/R05/F2_layered_deletion.csv (union cost exponent 3.07 in n, m = Theta(n^2)) and F3_hub_split.csv (closure exponent 2.93); audit/COST_EVIDENCE.md |
| E06 | confirmed-audit | Lean: `Inv.candidate_exists`, `Inv.dfs_meets_selection_rule` ; audit: Lean proves the corrected rule (Inv.dfs_meets_selection_rule, candidate_exists); the O(/P/ n) cost of the literal scan is read off Algorithm 2 lines 13/22 and is not a Lean cost theorem |
| E07 | confirmed-lean | Lean: `Complexity.query_cost_rootArray`, `UnionFind.chain_depth`, `UnionFind.compress_depth_le_one`, `UnionFind.unionFind_find_worst_linear` ; audit: audit/CITATION_AUDIT.md (COR-8): path compression alone has Theta(n + f(1+log_{2+f/n} n)); the inverse-Ackermann bound needs union by rank/size ; python: evidence/R05/F5_union_find_depth.csv; audit/COST_EVIDENCE.md (the planned 'chain under the printed algorithm' did not reproduce, so the erratum was restated) |
| E08 | confirmed-lean | Lean: `Digraph.nontrivial_iff`, `Digraph.not_literallyTrivial` |
| E09 | confirmed-lean | Lean: `Inv.query_self_iff`, `query_reflexive_reading_fails` |
| E10 | confirmed-lean | Lean: `simpleOracle_good` |
| E11 | confirmed-audit | audit: progress/TRANSCRIPTION.md: Algorithm 2 lines 16 and 23 use succ; the Lean RemoveRun models use G.succ |
| E12 | confirmed-audit | audit: audit/IMPLEMENTATION_DIVERGENCE.md (divergences D1-D10, with differential results in evidence/R04/report.json: the released code passed all 1.05M exhaustive and 125k random updates/batches); audit/FIGURES_AUDIT.md (Appendix A sentences 7-9 describe the code) |
| E13 | confirmed-audit | audit: audit/IMPLEMENTATION_DIVERGENCE.md (divergences D1-D10, with differential results in evidence/R04/report.json: the released code passed all 1.05M exhaustive and 125k random updates/batches) |
| E14 | confirmed-lean | Lean: `Appendix.ExampleA.fig3_edge_list`, `Appendix.ExampleA.fig3_labels` ; audit: audit/FIGURES_AUDIT.md; evidence/R06/figures_diff.json; rendered page evidence/R06/page-16.png |
| E15 | confirmed-lean | Lean: `Appendix.ExampleA.component9`, `Appendix.ExampleA.ignored_components` ; audit: audit/FIGURES_AUDIT.md (sentences 3 and 7): line 9 tests reaching x_c = component 7; component 9 is in reach[{3,4}] only |
| E16 | confirmed-lean | Lean: `Complexity.Space.lless_storage`, `Complexity.Space.order_storage`, `Complexity.Space.reachStorage_le_tri`, `Complexity.Space.tournament_not_maximizer`, `Complexity.Space.tournament_storage` ; python: evidence/R05/F6_storage.csv and F6_storage_exhaustive.csv: tournament n(n-1)/2, with self-loops n(n+1)/2 = exhaustive maximum for n <= 4 |
| E17 | confirmed-lean | Lean: `Misc.nontrivialSet_monotone`, `Misc.sccCount_antitone` |
| E18 | confirmed-audit | audit: audit/CITATION_AUDIT.md (REL-3, REL-4, REL-12): the cited sources do not support worst-case O(n^2); AlgoWiki lists O(V^2+VE) for Purdom; BMM reduces to closure. Primary texts not accessed. |
| E19 | confirmed-audit | audit: audit/CITATION_AUDIT.md (REL-9, REL-14, REL-20): O~(m) not O(m); O~(m sqrt n); Roditty initialization O(mn); Sankowski randomized; King amortized |
| E20 | confirmed-lean | Lean: `Appendix.BatchDelete.batchDelete_perEdge_filter_unsound` |
| E21 | confirmed-lean | Lean: `Appendix.BatchDelete.batch_netting_invalid_counterexample` |
| E22 | confirmed-lean | Lean: `Appendix.BatchDelete.selfloop_deletion_matters` |
| E23 | confirmed-audit | Lean: `UnionFind.unionFind_find_worst_linear` ; audit: reading: worst-case-per-update bounds are proved (removeEdgeFix_cost_le, addEdgeFix_cost_le); only the union-find part is amortized (E07, unionFind_find_worst_linear) |
| E24 | confirmed-audit | audit: audit/EMPIRICAL_AUDIT.md EXP-4: Inc > OL fails on rows n = 2..5 of the real-CFG table (table check by ref/empirical_audit.py, evidence/R08/empirical_audit.json) |
| E25 | confirmed-lean | Lean: `Appendix.RandomGraphs.random_graph_nontrivial` |
| E26 | confirmed-audit |  |
| E27 | confirmed-audit |  |
