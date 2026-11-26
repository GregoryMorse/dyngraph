# Round log (append-only)

## 2026-10-12, R00: planning bootstrap (done)

**Sources.**

- Created `sccreach/` and downloaded the published PDF
  (`https://publikacio.uni-eszterhazy.hu/9297/1/88_106.pdf`,
  sha256 59f4f9f2…8c4c). Extracted its text with `pdftotext 4.00 -enc UTF-8 -layout`.
- Copied the journal TeX, references.bib and the three figure .dot files, plus the
  reference TeX, from `D:/OneDrive/Documents/Projects/ELTE/increachscc/`.
- Copied `sccreach.py` and `graph.py` with `git show f5efb494:<file>`; both are
  unmodified in the working tree.
- Manifest: `source/SOURCES.json` (10 files). `tools/source_manifest.py --verify` passes.

**Checks.**

- The published PDF text matches the journal TeX for both algorithms and Section 4.
  Abstract and contributions state O(m+n^2).
- Planning prechecks (`evidence/planning/`, non-admissible):
  - E02: literal Algorithm 2 with line 13 repaired is stale on Appendix A.
  - E04: 2^(k+1)-1 root visits on 4k+2 vertices.
  - E24: Figure 1 data shows incremental < offline for n = 2..5.
- Palomar requirements were read from palomar-registry.org/how-to-submit and the
  PalomarTemplate files:
  - `module` in every file;
  - Challenge at most 1000 lines;
  - standard axioms only;
  - `formalization.yaml` v0.4;
  - toolchain v4.35.0-rc2 or later.

**Ledgers.** Wrote `claims.json` (130), `errata/errata.json` (25), `ROUND_PLAN.json`
(50 rounds + 6 optional), `PLAN.md`, `AGENTS.md`, `README.md` and `tools/plan_tool.py`.
`plan_tool --check --render` passes.

No Lean was run in this round.

## 2026-10-12, R01: claim inventory anchored and completed (done)

**Done.**

- `tools/quotes.py` (normalized containment) and the quote, page and target checks in
  `tools/plan_tool.py --check`. A negative test (a corrupted quote) is reported as an error.
- 34 quotes rewritten as exact TeX fragments; 9 page numbers corrected; IMP-2/IMP-3 anchored.
- 27 claims added (INT-14..17, REL-17..23, ALG-21..24, COR-30..32, EXP-7..8, CON-2..3, APB-14..16,
  APC-7, A2-8): 157 claims in total. No renumbering.
- Tools kept: `tools/pagescan.py` (page check against the PDF text), `tools/coverage.py` (sentence
  coverage), `tools/r01_patch_quotes.py` and `tools/r01_add_claims.py` (one-off patches, for provenance).
- `audit/SWEEP_R01.md` records the method, corrections and decisions.
- User instruction recorded in `AGENTS.md` and `PLAN.md` (Fidelity policy): minimal paper changes,
  code as ground truth for intent.

**Gate.** `source_manifest.py --verify` OK (10 files); `plan_tool.py --check --render` OK
(50 rounds + 6 optional, 157 claims, 25 errata); every quote verified; every claim has class, page
(IMP-* implicit) and rounds. Local only, no Lean, negligible memory.

**Frozen `claims.json` sha256 (v1):** `9fde651c9da40b9c00d0ca0428353cf31f7b9efc7bb3e43807ffb610fee505fe`.
Later rounds may change statuses and add claims; the sha above identifies the R01 inventory.

## 2026-10-13, R02: errata pipeline (done)

- `tools/render_errata.py` renders `errata/errata.json` to `errata/sccreach_errata.tex`; `--build` runs
  pdflatex twice through `memory_exec.py` and fails on LaTeX errors, undefined references, labels that
  changed after pass 2, or overfull boxes over 10 pt.
- Main body lists confirmed-* errata only (currently none: "No erratum is confirmed yet"); Appendix A
  "Under investigation" lists the 25 candidates (flag `SHOW_CANDIDATES`, off in R48); Appendix B is the
  reserved place for the corrected algorithms (R48).
- Two fixes during the round: first build took about 3 minutes (MiKTeX first run); overfull boxes were
  removed by `\raggedright` and a narrower rule for typewriter tokens.
- Gate: SRC OK, LEDGER OK, `render_errata.py --build` exit 0, PDF 280,843 bytes (11 pages), log clean,
  0 overfull. Peak memory (runner): 260 MB committed, 168 MB summed working set.
- Evidence: `errata/sccreach_errata.pdf`, `errata/build.log`, `evidence/R02/memory.json`.

## 2026-10-13, R03: Python reference model (done)

- `ref/model.py`: digraph, ground truth by per-vertex DFS and Floyd-Warshall (cross-checked on every
  call; paths of length >= 1), union-find with `unmerge`, maintained state with `problems()`,
  Algorithm 1 (`literal`, `fixed`), Algorithm 2 (`literal` raises `Stuck` at line 13, `min`,
  `seednew`, `fixed`), choice strategies fifo/lifo/min/max/seeded-random, the Appendix A instance.
- `ref/test_model.py` (12 tests, pass): Figures 2-4 recomputed from the `.dot` sources; random
  insert/delete sequences (6 vertices, 60 sequences x 20 updates per strategy, 5 strategies).
- Results (evidence/R03): literal Algorithm 2 is stuck at line 13 on all 360 splitting deletions and
  nowhere else; `min` leaves component 2 with reach {3,...,10} on Appendix A and is wrong on 30/360
  random splits; `seednew` is wrong on Appendix A and on 310/360 splits; `fixed` is exact everywhere;
  literal and fixed Algorithm 1 are both correct; the layered family gives 2^(k+1)-1 root visits for
  LIFO (k=8: 511 visits on 34 vertices) but no blow-up for FIFO; Figure 3's graph lacks only the edge
  1->3 (E14, to be confirmed by R06).
- Errata E01, E02, E03, E04 -> `confirmed-computational` (python evidence is not admissible for the
  Lean claims; they stay open until R22/R24/R26). E04 nuance recorded: the exponential blow-up needs an
  unlucky but valid choice, so the printed "at most once" fails only as a worst case over choices.
- Errata PDF rebuilt (confirmed section now has four entries).
- Gate: SRC OK, LEDGER OK, tests pass, all four R03 gate conditions hold. Negligible memory.

## 2026-10-13, R04: exhaustive and differential testing (done)

- `ref/differential.py`; run (194 s, peak 33 MB working set through the memory runner):
  `--max-n 4 --random-updates 100000`. Report: `evidence/R04/report.json`, log `run.log`, `memory.json`.
- Model: corrected algorithms 0 failures on all graphs n <= 4 x all toggles x 5 strategies and 100k random
  updates; printed Algorithm 1 0 failures; printed Algorithm 2 stuck at line 13 on all 147,800 splits and
  nowhere else (all outcomes classified); `min` wrong 48/728 and `seednew` 630/728 at n <= 3.
- Released implementation (read-only temp copy, stub cfg/dfs): 0 failures and 0 exceptions on 1,053,250
  exhaustive updates, 100,000 random updates and 25,006 random batches. No new erratum.
- `audit/IMPLEMENTATION_DIVERGENCE.md`: divergences D1-D10 between code and printed algorithms;
  E12 and E13 -> `confirmed-audit`.
- Gate: SRC, LEDGER OK; all three R04 conditions hold.

## 2026-10-13, R05: cost instrumentation and adversarial families (done)

- `doc/COST_MODEL_DRAFT.md`, `ref/cost.py` (instrumented Alg. 1 literal/fixed and corrected Alg. 2, each run checked against the
  model), `ref/run_cost.py`, `evidence/R05/*.csv` + `summary.json`, `audit/COST_EVIDENCE.md`. Peak 55 MB.
- F1 E04 reproduced (2^(k+1)-1 visits, LIFO). F2/F3 E05(a),(b) reproduced (union exponent 3.07, closure exponent 2.93).
  F4 COR-19 holds. F6 E16 reproduced (tournament n(n-1)/2, with loops n(n+1)/2, exhaustive maximum n<=4).
- **F5 did not reproduce E07 as planned**: the printed Algorithm 1 keeps the union-find forest at depth <= 2 (line 8 finds every vertex
  of reach[yc]); only the released code builds a chain (depth 511 for 512 merges). E07 was restated (moderate; the O(1) claim holds for
  the printed algorithms via a depth-2 invariant, to be proved in R31; false for the released code). A first F5 harness bug (depth
  measured after a compressing check) was found and fixed during the round.
- Errata E04 (extended), E05, E07, E16 -> `confirmed-computational`. Gate: SRC, LEDGER, every family resolved.

## 2026-10-13, R06: figures and Appendix A provenance (done)

- `ref/figures_audit.py` (runs the released generator from a temp copy), `evidence/R06/figures_diff.json`, rendered published page 103
  (`page-15.png` = p. 102, `page-16.png` = p. 103), `audit/FIGURES_AUDIT.md`.
- Figure 2 identical to the generator and the model; Figure 3 lacks the edge 1->3 that the generator prints (confirmed on the published page);
  Figure 4 relabels the root of {5,6,7} (5 vs generator's 7) and shows the induced sub-graph by hand.
- All nine Appendix A sentences classified; sentences 7-9 describe the released code, not Algorithm 2.
- E14, E15 -> `confirmed-audit`; E12 evidence extended. Gate: SRC, LEDGER, every figure element and sentence classified.

## 2026-10-13, R07: citation audit (done)

- `audit/CITATION_AUDIT.md`, `audit/citation_audit.json` (every CITED claim, 17 plus COR-8, with verdict, quotes of at most 25 words, URL, access
  date); generator `tools/r07_citation_audit.py`. Paywalled/scanned primary sources were not circumvented; verdicts say where only an
  abstract, a bib copy, a survey or a search snippet was available.
- Findings: Bernstein et al. is O~(m), previous best O~(m sqrt n) (tildes missing); Roditty initialization is O(mn); Sankowski is randomized;
  King is amortized; Purdom/Nuutila give no worst-case O(n^2) (secondary source: O(V^2+VE)); Karczmarz-Smulewicz, Haeupler et al.,
  Tarjan, Pearce, Nuutila-Soisalon-Soininen space bounds check out; the hyperloop-nesting-forest attribution for Georgiadis et al. 2018
  is only partially verified.
- E18, E19 -> `confirmed-audit`; E07 literature part confirmed; 17 CITED claims -> `audited`.
- Gate: SRC, LEDGER, every CITED claim has a verdict.

## 2026-10-13, R08: empirical and Appendix C audit (done)

- `ref/empirical_audit.py` (output `evidence/R08/empirical_audit.json`, `memory.json`), `tools/r08_apply.py`, `audit/EMPIRICAL_AUDIT.md`.
- Tables: Inc < COL and Dec < COL on every row of data3 (316), data (20), data2 (20); Dec > Inc everywhere; Inc > OL fails only for
  n = 2..5 of data3 (E24 confirmed). Inc/OL is roughly constant only for real graphs (slope 0.46) and grows for locality graphs (0.66).
- Generator: random_digraph rejects repeated pairs (distinct edges) and keeps connectivity; self-loops allowed; non-trivial SCC in 466/466 samples (E25).
- nuutilaReachSCC is iterative and handles self-loops (EXP-1). Paper counts equal .gdl file counts incl. calls.gdl (new E26).
  Committed timing harness raises TypeError in experiment 2 (unhashable list, new E27).
- E24 -> confirmed-computational; E25, E26, E27 -> confirmed-audit. 9 EMPIRICAL claims -> audited.
- Gate: SRC, LEDGER, every EMPIRICAL claim has a verdict.

## 2026-10-13, R09: Lean scaffold and compliance checker (done)

- formal/ scaffold (lakefile.toml, lean-toolchain v4.35.0-rc3, SccReach/Challenge/Solution/Audit), LEAN_NOTES.md, tools/check.py (module header, forbidden tokens, caps, axiom log).
- Module spike: decide/rfl across modules needs @[expose] in a public section; confirmed by a failing probe. Peak committed 489 MB (evidence/R09).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R10: Comparator and Palomar mechanics spike (done)

- Fetched PalomarTemplate files (formal/palomar_reference), wrote comparator.json, PALOMAR_NOTES.md, tools/gen_challenge.py skeleton.
- Comparator (rc3 toolchain on .78, 6 GB cgroup, no swap): toy accepted by con-ron, nanoda and Lean kernel; changed theorem statement rejected.
- Caveat: a changed definition body was accepted, so Challenge definitions are checked textually by gen_challenge.py --check.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R11: Vertex-set layer and kernel-evaluation spike (done)

- VSet n := Fin n -> Prop with mem/empty/singleton/union/inter/sdiff, ext, simp lemmas, card with card_mono/card_lt_of_ssubset/card_le.
- Kernel spike: Warshall closure of the Appendix A graph decided (reachability facts, 45 pairs) quickly; decision recorded in LEAN_NOTES.md (predicates instead of bitmasks). Peak committed 511 MB.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R12: Digraphs, edge updates, paths (done)

- Digraph (successor sets), insertEdge/deleteEdge/subGraph/pred/succ/edgeCount, Reaches (length >= 1), ReachesRefl, trans/head/tail lemmas, reaches_insertEdge_iff, reaches_deleteEdge_cases, reaches_iff_deleteEdge, edgeCount_le_sq.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R13a: SCCs, triviality, condensation (SCC theory) (done)

- SCC.lean: SameSCC equivalence, sccOf, maximality, Nontrivial (= Reaches v v) with nontrivial_iff, not_literallyTrivial (E08 -> confirmed-lean), CEdge condensation, cpath_reaches_not_back, condensation_acyclic.
- Split R13 into R13a (done) and R13b (COR-28, loopless DAG bound, todo).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R13b: Loopless DAG edge bound (COR-28) (done)

- DAG.lean: 2*edgeCount = sum over ordered pairs of both directions; dag_edgeCount_le (2m <= n(n-1) for loopless acyclic digraphs); tournament acyclic and 2m = n(n-1) (COR-28).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R14: Maintained state, invariant and queries (done)

- Spec/State.lean: State (find, dom, scc, reach), Inv, query; scc_correct, reach_correct, query_correct (paths >= 1), query_root_independent, rootEdge_acyclic (COR-3).
- INT-2/E09 and ALG-17 stay open (E09 needs the empty-state counterexample of R15; ALG-17 has the cost part in R33).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R15: Executable closure, offline state, initialization (done)

- Closure.lean: Warshall on Bool matrices equals Reaches (warshall_iff, via PIn paths with intermediates in S); KernelEval transfers Appendix A closure facts to Reaches.
- Offline.lean: offline G (epsilon-chosen roots, not minimum index) with offline_inv; initial empty-graph state with initial_inv; query_self_iff and query_reflexive_reading_fails (E09 -> confirmed-lean).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R16: Insertion lemmas (graph theory) (done)

- Update/Insert.lean: reaches_insert_loop (+ nontrivial case), reaches_insert_sameSCC, sameSCC_insert_of_not_reaches, sameSCC_insert_merge (merge set = vertices on b ->* w ->* a), insert_cases; new reach is reaches_insertEdge_iff (R12).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R17: Deletion lemmas (graph theory) (done)

- Update/Delete.lean: loop deletion lemmas, reaches_delete_of_reaches / scc_intact_iff (ALG-5), convex sets and subgraph locality (ALG-12), lost_pair, reaches_succ_decomp (successor decomposition), insert_changes_scc_iff (ALG-8), delete_cases.
- Claims ALG-3,4,5,6,8,9,12,13,20 -> proved.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R18: Processing orders (selection rule and DFS postorder) (done)

- Order.lean: exists_minimal, succ_first (successors-first for any rule-following run), Inv.candidate_exists; Dfs.lean: recursive DFS with fuel n+1, visit_spec invariant, dfs_reverse_postorder (nodup, exactly the reachable nodes, every node before its neighbours), dfs_order_rule; DfsBridge.lean: predecessor-component adjacency, acyclicity, Sr_transGen, dfs_meets_selection_rule.
- ALG-14 and COR-4 proved; A2-6 stays open for the cost part (R36).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R19: Algorithm 1 transcribed literally (done)

- Algorithm 1 transcribed as relation AddRun/PropRun in SccReach/Defs.lean (literal/fixed variants, cost-instrumented); TRANSCRIPTION.md line table.
- Fuel replaced by relational semantics; Appendix A comparison deferred to R21.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R20: Algorithm 1: early branches and merge phase (done)

- Lines 1-12 of Algorithm 1 proved: loop_nonroot/loop_root, same_scc, noMerge_mid, mergePhase_mid (fold_spec closed form of the merge loop; merge_mem_iff characterises merged vertices as mergeSet).
- Defined Mid, the intermediate invariant for the propagation (structure of G+e, old reach for roots other than find x, sandwich for reach[find x], seed R contains reach(y) and lies in new reach(x)).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R21: Algorithm 1: propagation and correctness of the literal algorithm (done)

- AddRun.correct: every terminating run of Algorithm 1 (all choices at line 15, both variants of line 17) maps Inv G to Inv (G+(x,y)); AddRun.exists: a run exists (weight sum (n+1)^rank decreases at every iteration).
- Loop invariant PI (exactness of visited roots, base values of others, pred-closure, affected set); revisits idempotent via T_aff. Appendix A add(5,3) comparison is subsumed by the all-runs theorem (no separate evaluation made).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R22: Algorithm 1 corrected (root visited test) (done)

- Corrected Algorithm 1 (Variant.fixed, abbrev AddRunFix): pending/visited roots stay disjoint (PI.step_fixed_disj), visits + |V| <= n (prop_fixed_visits, AddRun.fixed_visits_le); printed and corrected variants give identical queries (AddRun.variants_agree).
- A1-6 proved (termination for both variants); A1-5/COR-6 stay open until R35 (the literal variant's exponential revisits need a witness).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R23: Algorithm 2 transcribed literally (done)

- Algorithm 2 transcribed as RemoveRun/RebuildRun/SubRun (variants literal/min/seedNew/fixed, oracle abstraction, stuck = no derivation); TRANSCRIPTION.md extended.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R24: Algorithm 2 refuted as printed (done)

- E01-E03 confirmed in Lean: removeEdgeLit_stuck_of_split (no run when the oracle returns >=1 components, >1 means split), removeEdgeMin_not_inv + 3-vertex instance (stale reach of external predecessor), removeEdgeSeedNew_not_inv + 4-vertex instance (own vertices subtracted).
- Instances use minimal graphs with an oracle only constrained by its answer shape; the Appendix A instance by decide is deferred to R26 (needs the R25 oracle and the corrected algorithm for comparison).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R25: nuutilaReachSCC contract and a verified oracle (done)

- Oracle.Good states the nuutilaReachSCC contract (E10: roots in S, unique per SCC, members, subreach = paths >= 1 inside subGraph S); simpleOracle (canonical roots) meets it (simpleOracle_good); oracleCost provisional (R36).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R26: Algorithm 2 corrected (done)

- RemoveRunFix/RemoveRunLit abbreviations; F1-F5 identified with the branches of rebuildCand/splitSeed/predsRem; E11 (succ use) documented in TRANSCRIPTION.md.
- Totality is a theorem (R29); Appendix A evaluation moved to R39-R41 (APA-7).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R27: Corrected Algorithm 2: intact check and rebuild loop (done)

- RemoveRebuild.lean: intact_inv (card 1 => y still reachable, state valid unchanged, A2-2); RI loop invariant (processed sub-components exact members/find/scc/reach for G, pending ones untouched, outside SCC unchanged) with RI.init, RI.step (reach_new via the exit lemma reaches_exit and closed-form unionComp_find), RebuildRun.correct and RebuildRun.exists (sink-first candidate exists via exists_minimal) for the repaired variants (A2-3).
- Setting: RebuildEnv (Inv G0 st, G <= G0, no lost pair from successors of the old SCC, SubOK from Oracle.Good); the full Inv for the split case is R28-R29.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R28: Corrected Algorithm 2: subtraction propagation (non-split case) (done)

- RemovePropagate.lean: PropEnv (abstract start-state facts: partition for G, exact old reach for G0, lost region R, frozen set Z, seed P0) and loop invariant SI; SI.succ_ex (successor components are final when chosen, by the line-22 order and the first-hit lemma), SI.new_reach (line 23 gives exactly the new reach), SI.step, SubRun.correct, SubRun.exists (totality), SI.final / SubRun.inv_of_final.
- Non-split instance: PropEnv.nosplit, nosplit_inv, nosplit_exists, RemoveRun.nosplit_inv (A2-5 non-split; ALG-24). Same machinery with Z = old SCC and seed = external predecessors serves the split case in R29.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R29: Corrected Algorithm 2: split case and main theorem (done)

- RemoveCorrect.lean: removeEdgeFix_correct for every run, every oracle meeting Oracle.Good (and simpleOracle): self-loop branch (loopTrivial_inv, loopOther_inv), intact_inv, nosplit_inv, split via RebuildEnv.of_split + RebuildRun.correct + PropEnv.split (Z = old SCC, seed = external predecessors, E02) + SubRun.correct.
- removeEdgeFix_exists: a run always exists (never stuck), RebuildRun.exists/SubRun.exists; removeEdgeMin_exists_split: the E02 refutation is not vacuous. Existence of a seedNew run is not proved (termination of the E04 visited test is not needed for the correction).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R30: Fully dynamic correctness and semantic determinism (done)

- Dynamic.lean: Upd, StepRun (Alg 1 either variant, corrected Alg 2 with an oracle meeting Oracle.Good; deleting an absent edge is a no-op), DynRun over a list; Dynamic.run_inv / prefix_inv (Inv and correct queries after every prefix from the empty graph, IMP-1), run_exists (never stuck), semantics_independent_of_choices (same graph, same query answers for any choices, oracles, variants; ABS-2, IMP-2).
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R31: Union-find refinement (done)

- Union-find refinement: link/compress/reset on parent arrays with abs simulation lemmas
- unmerge needs a complete set (reset_incomplete); ALG-1 and ALG-21 proved
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R32: Freeze the cost model (done)

- Cost model frozen: Lean charges aligned with ref/cost.py, doc/COST_MODEL.md
- Cross-check theorems insert01_cost / delete01_cost match crosscheck.json
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R33: Constant-time cases and query cost (done)

- Self-loop O(1), root-array query cost 2, linear worst-case find (chain_depth) for arg-order union-find
- E07 stays confirmed-computational: Lean proves the chain at union level, printed-Alg1 depth<=2 is R05 evidence
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R34: Insertion upper bound (done)

- addEdgeFix_cost_le: cost <= 8(m+n^2+n), finds <= m+n+3; UF variant with F per find
- Disjoint-component scan lemma sumOver_partition; COR-9/INT-11 stay open until R35/R36
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R35: Insertion lower bounds (done)

- Printed Alg1 exponential visits on layered family (2^(k+1)-1, E04 confirmed-lean); halves family flips exactly (n/2)^2 answers
- A1-5, COR-6 proved-corrected; COR-9, COR-19 proved
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R36: Deletion upper bound (done)

- Deletion upper bound: removeEdgeFix_cost_le (total <= 16(n m + n^2 + n), visits <= 2n) for every oracle/choice
- Rebuild loop and SubRun cost lemmas by induction; closure cost single-root <= n (intact total <= n+2); selection of v is free in the model
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R37: Deletion lower bound (done)

- E05 lower bound: removeEdgeFix_cost_lower and deletion_not_linear on the layered DAG (n=3k+2), >= k(k+1)k set elements in every run
- With R36 the O(n m + n^2) deletion bound is tight for line 23; COR-12/INT-11/ABS-1 stay open (oracle closure family, E07, final wording)
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R38: Space bounds and set identity (done)

- Space: members_total_eq_n, reachStorage_le_tri (n(n+1)/2, attained by the looped order), reachStorage_le_sq; tournament exactly n(n-1)/2, loopless 2-cycle family n(n-1)/2+1 beats it (E16)
- diff_unionList_eq (COR-25); loopless upper bound n(n-1)/2+1 and COR-26 not formalized (E16 note records it)
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R39: Appendix A in Lean (done)

- Appendix A in Lean: Figures 2-4 labels hold for every valid state (fig2_labels, fig3_labels, fig4_oracle), published roots form valid states, add/delete examples for every run
- E14 (edge 1->3 missing from the Figure 3 list) and E15 (line 9 tests the source component 7; component 9 only below {3,4}) confirmed in Lean; literal Algorithm 2 has no run on the example (literal_stuck)
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R40: Appendix B: insertion batching (done)

- Appendix B insertion batching: APB-2/6/7/10 proved in Appendix/BatchInsert.lean
- Next: R41 decremental batching (APB-4,8,9,13; E20-E22)
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R41: Appendix B: deletion and intermixed batching (done)

- Appendix B deletion/intermixed batching: APB-4/8/9/13 proved; E20-E22 confirmed-lean (BatchDelete.lean)
- Next: R42 appendices
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R42: Appendix C and remaining introduction claims (done)

- Appendix C + intro: APC-2/3/5, REL-8/16, INT-10 proved; E17,E25 confirmed-lean (RandomGraphs.lean, Misc/Intro.lean); REL-12 (optional DFS closure) left open
- Next: R43 rationale claims
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R43: Coverage closure (done)

- Coverage closed: all 157 claims terminal (75 proved, 13 proved-corrected, 29 audited, 40 classified-informal); all 27 errata confirmed; audit/COVERAGE.md generated
- Next: R44
- Gate: SRC, LEDGER.

## 2026-10-13, R44: Challenge and Solution (done)

- Challenge.lean (776 lines, core-only) + Solution.lean + comparator.json generated by formal/tools/gen_challenge.py; 17 headline theorems, axioms audited
- Next: R45 mechanical gates on .78 (Comparator with imported-project Solution is untested)
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R45: Mechanical gates (done)

- Comparator PASS on .78 (con-ron, nanoda, Lean kernel) with an imported-project Solution; fresh-extract full build and axiom audit clean; definition_names restricted to def/abbrev (64)
- Next: R46 formalization.yaml / README
- Gate: SRC, LEDGER, LEAN.

## 2026-10-13, R46: formalization.yaml and documentation (done)

- formalization.yaml (generated, validated: v0.4, 105 alignment statements, 27 divergences) and formal/README.md; licence placeholder recorded (Apache-2.0 required by Palomar, user decision)
- Next: R47 independent fidelity and vacuity audit (fresh agent)
- Gate: SRC, LEDGER.

## 2026-10-13, R47: Independent fidelity and vacuity audit (done)

- Fidelity/vacuity audit (self-audit, audit/FIDELITY_AUDIT.md): findings F1-F3 resolved by RefuteWitness.lean and 5 new headline statements (22 total); Challenge 811 lines; independence caveat recorded
- Next: R48 final errata document; comparator to be re-run on the final tree in R49
- Gate: SRC, LEDGER.

## 2026-10-13, R48: Final errata document (done)

- Errata PDF final (15 pp): candidates off, all 27 errata confirmed, Lean names and formal tree hash cited, corrected Algorithms 1-2 typeset with the justifying Lean theorems
- Next: R49 export, clean-clone build + comparator on the final tree, RELEASE_READINESS.md; then stop for user decisions
- Gate: SRC, LEDGER.

## 2026-10-13, R49: Release bundle and user decisions (done)

- Release bundle prepared: tools/export.py writes export/ (70 files, 45 .lean, LICENSE placeholder, MANIFEST.sha256) and export.tgz (sha256 a72e7e24...). Clean-clone build of SccReach Challenge Solution Audit and lake comparator on .78: PASS (22 headlines, 3 kernels), evidence/R49. RELEASE_READINESS.md lists the user decisions: licence, public repo, Palomar submission, errata to journal, independent re-audit, optional X rounds. STOP here; no external action taken.
- Gate: SRC, LEDGER.

## 2026-10-13, X01: Port and verify sccreach.py insertion (with pruning) (done)

- Released insertion do_inc_reach_scc (with the pruning test ycomp in reach[v], increment r, seeds of merge and no-merge case) modelled as IncRun in SccReach/Proof/AddImpl.lean and proved correct (IncRun.correct) and total (IncRun.exists), for every choice of v. Invariant QI plus Settled chain argument; pruned ancestors are exact because y_c in reach[v] makes the old reach set complete. No new erratum: the code is byte-identical to the ICAI2026 tag.
- Gate: SRC, LEDGER.

## 2026-10-13, X02: Port and verify or refute sccreach.py deletion (reachFrom) (done)

- Released deletion do_dec_reach_scc modelled as DecRun (SccReach/Proof/DecImpl.lean, DecPass.lean) and proved correct (DecRun.correct) and total (DecRun.exists) for every oracle meeting the contract and every iteration order of its loops. Intact test check_reach modelled as G.Reaches x y; visited by the closure VisIn (visIn_iff to the ancestor form); reachFrom by its specification RFSpec; the final subtraction loop is verified (finalPass_inv). The rebuild reuses RebuildRun with reach overwritten by rs|subreach. Model limits: costs and the DFS/stack machines are not modelled. The over-approximated reach of the released code is repaired by the final pass, so no new erratum: the code is byte-identical to the ICAI2026 tag.
- Gate: SRC, LEDGER.

## 2026-10-13, X06: Closure reduction for split deletions (done)

- The reduction behind erratum E05(b) is a Lean theorem (SccReach/Proof/ClosureReduction.lean): for every acyclic digraph D on k >= 1 vertices the hub graph hub D (k+2 vertices, |E(D)|+2k+1 edges, built in linear time) has x and y in one component, and every state valid after deleting the hub edge x->y has reach sets that spell out the transitive closure of D (cut_closure). So every run of the corrected Algorithm 2 (removeEdgeFix_closure) and of the released do_dec_reach_scc (decRun_closure) computes the closure of D; closure_reduction packages existence of a valid pre-state and of a run. Cited in E05 and claims COR-12 and COR-15.
- Gate: SRC, LEDGER.

## 2026-10-13, X05: Union by rank with inverse-Ackermann bound (done)

- Union by rank with names (SccReach/Proof/RankUF.lean), the repair of E07: the invariant Good (forest, rank strictly increasing along parent links, root of rank k has a class of at least 2^k elements, name of a root lies in its class) is preserved by union by rank, path compression and unmerge of whole classes; union and unmerge implement State.union and State.unmerge on the abstract find map (abs_union, abs_reset, abs_union_state); every find in a reachable structure follows at most k parents with 2^k <= n (Reachable.find_depth), the worst-case O(log n) find. NOT formalized: the amortized inverse-Ackermann bound of union by rank with path compression (Tarjan 1975), which stays a literature result here; the released DisjointSet with ordered union keeps the linear worst case (unionFind_find_worst_linear). Cited in E07 and claim COR-8.
- Gate: SRC, LEDGER.

## 2026-10-13, X04: Port and verify the batch implementations (done)

- Released do_inc_batch_reach_scc refuted in Lean (E28): computable port, two 5-vertex acyclic examples violate Inv in both batch orders; decremental batch left test-validated only; X03 (Nuutila) open
- Gate: SRC, LEDGER.

## 2026-10-13, X03: Port and verify nuutila_reach_scc (done)

- Lean: the released nuutila_reach_scc (identical to the ICAI2026 tag), modelled as a recursive functional state machine (explicit stack = call stack, early return = done flag), meets Oracle.Good: SccReach.Nuutila.nuutilaOracle_good (Proof/Nuutila*.lean, 16 files).
- Proof: Tarjan root criterion (stack segment above a root is exactly its SCC), exact reach via the merge loop (skip test safe because Tset of roots is closed under reachability), early exit only when the component is all of subg, fuel bounded by undisc; three standard axioms, no sorry.
- Modelling gap flagged: the released code is iterative with an explicit (v, w, iterator) stack; the model is the recursion it simulates (its own comment). A Python mirror of the model agreed with the released code on 20000 random graphs (incl. subg). No defect found, no erratum.
- Gate: SRC, LEDGER.

## 2026-10-13, X07: Iterative nuutila_reach_scc machine and its simulation of the recursive model (done)

- Lean: the released iterative nuutila_reach_scc (explicit (v, w, iterator) stack) is transcribed as a small-step machine (Proof/NuutilaMach.lean: Frame, Mode pop/scan/fin, mstep); callM_spec/loopM_spec prove that a call frame runs to the recursive visit, so the machine halts and every halting run equals the recursive model (iter_final, IterRun.unique), for every key order.
- Call shapes of the released code: nuutila_reach_scc(succ, subg) with the full successor map (released_call_good: SubGood for G.subGraph S) and without subg (released_call_good_none, via slen > n); Prob now carries slen.
- Differential test (Test/NuutilaDiff.lean, data from tools/nuutila_diff.py, which runs the function text of sccreach.py): machine and recursive model agree with the released function on 5894 digraphs (all with loops on n<=3 with every subg, random n=4..6 with shuffled successor lists); negative controls reject wrong answers. The remaining trusted step is the line-by-line transcription of the Python into mstep.
- Gate: SRC, LEDGER.

## 2026-10-14, X08: Machines for visited, reachFrom and check_reach in the released deletion (done)

- Lean: the three loops of the released deletion are proved machines. check_reach (WL.CR; checkReach_spec: answer true iff x reaches y inside the convex component), the visited loop (WL.Star; visited_spec: closure of the seeds, equals VisIn by clo_iff_visIn) and reachFrom (MemoDFS.Run: memoised DFS with an explicit stack of (r, v) pairs; run_spec: exact reachability for every iteration order; needs only NoCycle, proved from FindOK by noCycle). All halt (checkReach_halts, visited_halts, run_exists).
- DecRunM (Proof/DecBridge.lean) is the released do_dec_reach_scc with these machines in place of the stand-ins VisIn/RFSpec/Reaches of DecRun; DecRunM.correct restores Inv, DecRunM.exists says a run exists. RFSpecOn weakens RFSpec to the keys that the final pass reads (finalPass_inv generalised). Python sets are lists with the right members; a missing key (KeyError in Python) is modelled by [] and is never reached.
- Gate: SRC, LEDGER.

## 2026-10-14, X09: Port and verify or refute the released decremental batch (done)

- Lean: the released decremental batch do_dec_batch_reach_scc is correct (not refuted; a 100000-graph fuzz found no counterexample either): DecRunB.correct restores Inv for the graph without the batch, DecRunB.exists says it never gets stuck. Any list of edges, any oracle meeting the contract, any iteration order.
- Proof layers: DecLost (LostCtx: first_lost/last_lost give the multi-edge lost pairs), DecBR (BR: state after the rebuild block; BR.findOK, BR.lostCtx), DecBatch1 (first loop as a fold, B1Inv/b1_spec: self-loop removals are single deletions of X02), DecBatch2 (unmergeAll, rbStep, RB invariant, rebuild_BR with fold_union_find), DecBatch3 (Loops3 = visited/reachFrom/final pass machines of X08, BF facts, DecRunB, correct, exists).
- Gate: SRC, LEDGER.

## 2026-10-14, X10: Kernel-level definition match and fidelity re-audit of the Palomar files (done)

- DefMatch (formal/tools/DefMatch.lean): kernel-term comparison of all 301 non-theorem constants of Challenge against SccReach (same type and value up to module-private names): 0 problems; negative control (changed simpleOracle body) detected; evidence/X10 (clean-clone build, Comparator accepts, DefMatch on .78).
- formalization.yaml and Challenge docstring regenerated: scope and divergences now state that the released implementation is verified by hand-transcribed machines (X01-X09, E28 refutes the batch insertion) and name the remaining trust gap (Python-to-Lean transcription) and the cited inverse-Ackermann bound; errata count 28; module map evidence/X10/modules.tsv.
- audit/FIDELITY_AUDIT.md: L4/L5/L6 updated, L7 (transcription gap) added.
- Gate: SRC, LEDGER.

## 2026-10-14, X17: Release refresh (done)

- inverse-Ackermann (RUF.Run.total_cost), UF cost in dynamic_uf_time, reverse index, all-sources closure, Nuutila loop D11; claims, Challenge (+unionfind_amortized, dynamic_uf_time), yaml, E07 refreshed
- Gate: SRC, LEDGER, LEAN.

## 2026-10-14, X18: Oracle and batch cost, erratum E29 (done)

- E29: the released nuutila_reach_scc merge loop is quadratic (r(r+1)/2 tests); one-line dedent applied to repository sccreach.py, tag copy unchanged; mergeLoop_eq_mergeFix proves equal output.
- Oracle machine work <= 3n+(3n+2)m (nuutila_work_le), removeEdgeFix_cost_machine; counted MemoDFS; DecRunBC.cost_le: b(n+3)+11n+6n^2+(4n+6)m for the decremental batch.
- Incremental batch stays refuted (E28); APB-11/12/15 informal.
- Gate: SRC, LEDGER, LEAN.

## 2026-10-14, X19: Incremental batch repair (E28), cost, offline reference (done)

- Repaired do_inc_batch_reach_scc (E28): stale edgescomp pre-merge loop removed, every cross edge goes through find, redundant cubic reach[z] union dropped (repo sccreach.py); 117440-instance differential check 0 failures (evidence/X19)
- Lean: IncRunB.correct/exists_full/exists_part (both fullrebuild variants, every set order), IncRunBC.cost_le b(3n+7)+8n^2+10n+7+(4n+10)m, offline reference offlineOf_inv / offline_cost_le
- errata E28 rewritten (cause = stale pre-merge loop), claims APB-1/3/6/7, COST_MODEL, D12
- Gate: SRC, LEDGER, LEAN.
- Clean-clone on .78 (evidence/X19): manifest OK, build SccReach Challenge Solution Audit exit 0 (no sorryAx; only the Challenge statements use sorry), Comparator "Your solution is okay!" (con-ron, nanoda, Lean kernel), DefMatch 376 non-theorem constants 0 problems; export.tgz sha256 2169c147...
