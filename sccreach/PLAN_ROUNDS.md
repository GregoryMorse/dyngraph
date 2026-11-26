# Round-by-round plan (generated)

Generated from `ROUND_PLAN.json` by `tools/plan_tool.py --render`; do not edit by hand.
Current round: **none**. Gate templates are listed at the end.

## P0 - Provenance and ledgers

### R00 - Planning bootstrap [done]

**Objective.** Create sccreach/, snapshot the sources with hashes, draft the claim inventory and errata candidates, and write this plan.

1. Download the published PDF; copy the journal and reference TeX, figure sources, and the released implementation at HEAD f5efb494.
2. Write source/SOURCES.json and tools/source_manifest.py.
3. Draft claims.json (all sections) and errata/errata.json (candidates), with planning prechecks in evidence/planning.
4. Write PLAN.md, AGENTS.md, README.md, ROUND_PLAN.json, tools/plan_tool.py, progress/HANDOFF.md.

- **Deliverables:** `source/**`, `claims.json`, `errata/errata.json`, `PLAN.md`, `AGENTS.md`, `README.md`, `ROUND_PLAN.json`, `tools/source_manifest.py`, `tools/plan_tool.py`, `progress/HANDOFF.md`, `progress/LOG.md`, `evidence/planning/**`
- **Gate:** SRC; LEDGER
- **Depends on:** -
- **Evidence class:** doc; **host:** local

### R01 - Anchor and complete the claim inventory [done]

**Objective.** Turn claims.json into a verified, complete inventory of the published paper.

1. Check every quote against source/journal_tex (exact wording) and source/published/88_106.layout.txt (page); fix pages and quotes.
2. Sweep every sentence of Sections 1-6, every algorithm line and Appendices A-C; add missing declarative claims (continue the ID prefixes, never renumber).
3. Extend tools/plan_tool.py --check to verify each quote (whitespace/math-normalized) occurs in the journal TeX.
4. Record the per-section sweep (sentence ranges, decisions) in audit/SWEEP_R01.md; record the sha256 of the frozen claims.json in progress/LOG.md.

- **Deliverables:** `claims.json (v1)`, `CLAIMS.md`, `audit/SWEEP_R01.md`, `tools/plan_tool.py (quote check)`
- **Gate:** SRC; LEDGER; all quotes verified by plan_tool; every claim has class, page (or null with reason) and >=1 round
- **Depends on:** R00
- **Evidence class:** audit; **host:** local

### R02 - Errata pipeline (JSON -> TeX -> PDF) [done]

**Objective.** Make errata/errata.json the single source of the user-facing errata document.

1. Write tools/render_errata.py: emits errata/sccreach_errata.tex (title, citation with DOI, legend, summary table, one subsection per erratum: location, published text, problem, correction, evidence, status). errata/ERRATA.md stays rendered by plan_tool.py.
2. Main body lists confirmed-* errata only; an appendix 'Under investigation' lists candidates (flag on until R48).
3. Reserve an appendix for the corrected Algorithms 1-2 (algorithmicx), filled in R48.
4. Build twice with MiKTeX pdflatex through the memory runner; fail on LaTeX errors, undefined references or overfull boxes > 10pt.

- **Deliverables:** `tools/render_errata.py`, `errata/sccreach_errata.tex`, `errata/sccreach_errata.pdf`, `errata/build.log`
- **Gate:** SRC; LEDGER; render_errata.py --build exits 0 and the PDF exists
- **Depends on:** R01
- **Evidence class:** doc; **host:** local

## P1 - Computational falsification (Python, non-admissible)

### R03 - Python reference model [done]

**Objective.** An independent executable reference for ground truth, the literal Algorithms 1-2, and the proposed corrections.

1. ref/model.py: digraph with succ/pred sets; ground truth by two independent methods (per-vertex DFS, Floyd-Warshall) cross-checked; canonical state; query semantics (paths of length >= 1).
2. Literal Algorithm 1 (vertex-based visited test) and literal Algorithm 2 with explicit STUCK when line 13 or 22 has no candidate.
3. Variants: Alg2-min (line 13 over Q only), Alg2-seednew (seed P with new sub-roots), corrected Alg1/Alg2 (root visited test, saved S0, external-predecessor seed, DFS order).
4. Choice strategies FIFO, LIFO, min, max, seeded random; Appendix A instance; ref/test_model.py.
5. Compare per-component member sets (root names may differ) with Figures 2-4.

- **Deliverables:** `ref/model.py`, `ref/test_model.py`, `evidence/R03/appendixA_replay.json`
- **Gate:** SRC; LEDGER; tests pass; literal Alg2 STUCK on every split; Alg2-min leaves reach of component 2 containing 3,4,9 (E02); Alg2-seednew counterexample found or E03 rejected; corrected algorithms equal ground truth
- **Depends on:** R01
- **Evidence class:** python; **host:** local
- **Errata:** E01, E02, E03, E04

### R04 - Exhaustive and differential testing (incl. the released implementation) [done]

**Objective.** Falsify on all small graphs before proving; test the released sccreach.py read-only.

1. All digraphs with n <= 3 and n = 4 (65,536 graphs, self-loops included) x every single insertion/deletion; seeded random update sequences up to n = 8 (>= 100,000 updates).
2. Run corrected and literal algorithms under every choice strategy against ground truth.
3. Import source/implementation/sccreach.py and graph.py from a temporary copy (python -I, explicit sys.path); run do_inc/do_dec and both batch functions against ground truth; never edit the repository copies.
4. Minimize every failure; write audit/IMPLEMENTATION_DIVERGENCE.md (E12, E13); open a new erratum candidate for any implementation failure.

- **Deliverables:** `ref/differential.py`, `evidence/R04/report.json`, `audit/IMPLEMENTATION_DIVERGENCE.md`
- **Gate:** SRC; LEDGER; corrected algorithms: 0 failures; literal Alg1: 0 failures; every literal Alg2 outcome classified
- **Depends on:** R03
- **Evidence class:** python; **host:** local (server .111/.78 if > 15 min)
- **Claims:** EXP-2, IMP-3
- **Errata:** E12, E13

### R05 - Cost instrumentation and adversarial families [done]

**Objective.** Measure the quantities the complexity claims are about before freezing a Lean cost model.

1. Draft doc/COST_MODEL_DRAFT.md: unit costs for component visits, adjacency entries scanned, set elements touched by union/difference, membership probes, find steps; map each to the paper's own accounting phrases.
2. Instrument the reference model (ref/cost.py).
3. Families: F1 layered 2-cycles (E04); F2 layered deletion (E05a); F3 hub-split DAG (E05b); F4 halves (COR-19); F5 union-find chain via Algorithm 1 merges (E07); F6 transitive tournament and loop variants (E16).
4. Fit growth exponents; write evidence tables (CSV) and audit/COST_EVIDENCE.md.

- **Deliverables:** `doc/COST_MODEL_DRAFT.md`, `ref/cost.py`, `evidence/R05/*.csv`, `audit/COST_EVIDENCE.md`
- **Gate:** SRC; LEDGER; each family matches the predicted growth, or the erratum is downgraded/rejected with the reason
- **Depends on:** R03
- **Evidence class:** python; **host:** local
- **Errata:** E04, E05, E07, E16

### R06 - Figures and Appendix A provenance [done]

**Objective.** Check Figures 2-4 and the Appendix A text against the algorithms and the figure generator.

1. Run sccreach.paper_inc_dec_scc from a temporary copy into a temp directory; diff its dot output against source/journal_tex/*.dot and the published figure text.
2. Explain the missing edge 1->3 in Figure 3 (generator vs hand edit) (E14).
3. Check every label and DAG edge of Figures 2-4, and each Appendix A sentence (E12, E15).

- **Deliverables:** `audit/FIGURES_AUDIT.md`, `evidence/R06/*`
- **Gate:** SRC; LEDGER; every figure element and Appendix A sentence classified
- **Depends on:** R03
- **Evidence class:** audit; **host:** local
- **Errata:** E12, E14

### R07 - Citation audit [done]

**Objective.** Verify every cited bound and the union-find literature claim.

1. For each CITED claim and COR-8/E07: find the primary source (DOI landing page or author copy), record exact bound, model (worst-case/amortized/expected/randomized), a quote of at most 25 words, URL and access date.
2. Check Tarjan-van Leeuwen 1984 for linking without rank (E07); Nuutila 1994 and Purdom 1970 for closure bounds (E18); Bernstein et al. 2019 and the other dynamic bounds (E19).
3. Never circumvent paywalls; mark 'unverifiable-access' instead of guessing.

- **Deliverables:** `audit/CITATION_AUDIT.md`, `audit/citation_audit.json`
- **Gate:** SRC; LEDGER; every CITED claim has a verdict; E07/E18/E19 literature parts confirmed-audit or rejected
- **Depends on:** R01
- **Evidence class:** audit; **host:** local
- **Claims:** INT-13, REL-1, REL-2, REL-3, REL-4, REL-5, REL-6, REL-7, REL-9, REL-10, REL-11, REL-12, REL-13, REL-14, COR-8, REL-17, REL-18, REL-19, REL-20, REL-21
- **Errata:** E07, E18, E19

### R08 - Empirical and Appendix C audit [done]

**Objective.** Audit the experimental statements against the repository and the embedded data.

1. Re-run the embedded-table checks (E24) from the journal TeX.
2. Count functions per binary in cfgs/ against EXP-3.
3. Read graph.random_digraph / random_local_digraph: distinct edges, self-loops, connectivity maintenance (E25, APC-1).
4. Confirm iterative (non-recursive) implementations and self-loop support (EXP-1).
5. Optional: re-run a small benchmark subset on .111 or .78 (not required for closure).

- **Deliverables:** `audit/EMPIRICAL_AUDIT.md`, `evidence/R08/*`
- **Gate:** SRC; LEDGER; every EMPIRICAL claim has a verdict
- **Depends on:** R01
- **Evidence class:** audit; **host:** local
- **Claims:** ABS-3, EXP-1, EXP-2, EXP-3, EXP-4, EXP-5, APC-1, IMP-3, EXP-7, EXP-8
- **Errata:** E24, E25, E26, E27

## P2 - Lean infrastructure and Palomar mechanics

### R09 - Lean scaffold and compliance checker [done]

**Objective.** A Palomar-shaped, core-only Lean project that builds under the memory runner.

1. Create formal/ with lean-toolchain (v4.35.0-rc3), lakefile.toml (package sccreach; lean_libs SccReach, Challenge, Solution; low-memory Lean args as in enum_paper/formal), SccReach.lean, Challenge.lean, Solution.lean, Audit.lean, .gitignore.
2. Spike the module system: `module`, `public import`, `@[expose] public section`; confirm decide/rfl across modules on exposed definitions; write findings to formal/LEAN_NOTES.md.
3. tools/check.py: module header on every .lean; forbidden tokens; per-file line cap; Challenge caps; #print axioms audit of every theorem named in comparator.json/Audit.lean against the allowed set.

- **Deliverables:** `formal/lean-toolchain`, `formal/lakefile.toml`, `formal/*.lean`, `formal/tools/check.py`, `formal/LEAN_NOTES.md`
- **Gate:** SRC; LEDGER; LEAN; peak memory recorded from the runner stats
- **Depends on:** R01
- **Evidence class:** lean; **host:** local

### R10 - Comparator and Palomar mechanics spike [done]

**Objective.** Prove the end-to-end Palomar mechanics on a toy result before any real content.

1. Confirm `lake comparator` (or Palomar's documented command) in v4.35.0-rc3.
2. Read (do not run blindly) PalomarTemplate's comparator.json, scripts/verify-comparator.sh, validate-formalization.rb and the formalization.yaml schema; save copies under formal/palomar_reference/ as untrusted data.
3. Write formal/comparator.json for the toy; run Comparator (locally under the runner, or on .111/.78 with a cgroup cap if memory exceeds the runner).
4. Negative control: a Solution whose statement differs must fail.
5. Decide the Challenge generation scheme: SccReach/Defs.lean is the single source; tools/gen_challenge.py copies its exposed definitions verbatim into Challenge.lean; confirm Comparator accepts the duplicated definitions.

- **Deliverables:** `formal/comparator.json`, `formal/PALOMAR_NOTES.md`, `formal/tools/gen_challenge.py (skeleton)`, `evidence/R10/comparator_*.log`
- **Gate:** SRC; LEDGER; LEAN; comparator passes on the toy and fails on the negative control
- **Depends on:** R09
- **Evidence class:** lean; **host:** local or server

### R11 - Vertex-set layer and kernel-evaluation spike [done]

**Objective.** Pick and verify the finite-set representation used by all algorithms.

1. Implement VSet n as a Nat bitmask bounded by 2^n (kernel-accelerated land/lor/xor/shift/testBit), with mem, empty, singleton, union, inter, diff, card, extensionality, and simp lemmas.
2. Spike: closure of the Appendix A graph (n = 10) by bitmask iteration; prove a reachability fact by decide; record time and memory.
3. If too slow, switch representation (Array Bool / List) and record the decision in LEAN_NOTES.md.

- **Deliverables:** `formal/SccReach/Basic/VSet.lean`, `formal/SccReach/Test/KernelEval.lean`
- **Gate:** SRC; LEDGER; LEAN; decide on the n = 10 closure finishes within the runner limits
- **Depends on:** R10
- **Evidence class:** lean; **host:** local

## P3 - Specification and graph theory

### R12 - Digraphs, edge updates, paths [done]

**Objective.** Graph foundations with path lemmas for single-edge updates.

1. Digraph n (successor masks), edge count m, insertEdge, deleteEdge, pred, succ, subGraph.
2. Reaches (paths of length >= 1, TransGen-style) and ReachesRefl.
3. reaches_insert_iff (paths through the new edge), reaches_delete_mono, reaches_delete_iff_avoid, edgeCount_le_sq.

- **Deliverables:** `formal/SccReach/Basic/Digraph.lean`, `formal/SccReach/Basic/Paths.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R11
- **Evidence class:** lean; **host:** local
- **Claims:** INT-1, INT-2, INT-7, ALG-19, INT-14

### R13 - SCCs, triviality, condensation [split]

**Objective.** SCC theory used by every later round.

1. SameSCC (equal or mutually reachable) is an equivalence; SCCs are maximal.
2. Nontrivial v := Reaches v v; prove it matches the paper's intent; prove the literal trivial-node condition is unsatisfiable with reflexive reachability (E08).
3. Condensation relation on components is acyclic (INT-5, COR-3).
4. Loopless DAG edge count <= n(n-1)/2, attained by the transitive tournament (COR-28).

- **Deliverables:** `formal/SccReach/Basic/SCC.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R12
- **Evidence class:** lean; **host:** local
- **Claims:** INT-3, INT-4, INT-5, COR-3, COR-28
- **Errata:** E08

### R13a - SCCs, triviality, condensation (SCC theory) [done]

**Objective.** SCC theory used by every later round.

1. SameSCC (equal or mutually reachable) is an equivalence; SCCs are maximal.
2. Nontrivial v := Reaches v v; prove it matches the paper's intent; prove the literal trivial-node condition is unsatisfiable with reflexive reachability (E08).
3. Condensation relation on components is acyclic (INT-5, COR-3).

- **Deliverables:** `formal/SccReach/Basic/SCC.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R12
- **Evidence class:** lean; **host:** local

### R13b - Loopless DAG edge bound (COR-28) [done]

**Objective.** Edge-count extremes for acyclic digraphs.

1. Loopless DAG edge count <= n(n-1)/2, attained by the transitive tournament (COR-28).

- **Deliverables:** `formal/SccReach/Basic/DAG.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R13a
- **Evidence class:** lean; **host:** local

### R14 - Maintained state, invariant and queries [done]

**Objective.** Specify exactly what lp/scc/reach must contain and prove the queries correct.

1. State: root map, members per root, reach per root (VSet).
2. Inv G st: roots are SCC representatives (any choice), members are exact SCCs, reach r = vertices reachable by paths of length >= 1 from the component.
3. query_correct: Inv -> (find y in reach[find x] <-> Reaches G x y), with the x = y case stated explicitly (E09); sccOf_correct; reachesSet_correct.
4. Root-choice independence: any two Inv states for G answer all queries identically (INT-6, ALG-10); reach relation among roots acyclic (COR-3).

- **Deliverables:** `formal/SccReach/Spec/State.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R13a
- **Evidence class:** lean; **host:** local
- **Claims:** INT-2, INT-6, ALG-10, ALG-16, ALG-17, COR-3, ALG-23
- **Errata:** E09

### R15 - Executable closure, offline state, initialization [done]

**Objective.** Ground truth inside Lean and the base case of the dynamic theorem.

1. Bitmask closure fixpoint proved equal to Reaches.
2. offline G: canonical state (minimum-index roots) with offline_inv.
3. Empty-graph state (every vertex a singleton, empty reach) satisfies Inv.

- **Deliverables:** `formal/SccReach/Spec/Offline.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R14
- **Evidence class:** lean; **host:** local

### R16 - Insertion lemmas (graph theory) [done]

**Objective.** Everything Algorithm 1 relies on, proved on graphs, independent of the algorithm.

1. Self-loop insertion: SCC partition unchanged; reachability gains only (x,x).
2. Insertion inside an SCC changes nothing.
3. Merge happens iff y reaches x; the new SCC of x is SCC(x) together with every SCC reachable from y that reaches x (ALG-8, ALG-9).
4. New reach of u = old reach + (reach of y plus y) exactly when u reaches* x (ALG-13).
5. Insertion case classification (ALG-6, cases i-ii).

- **Deliverables:** `formal/SccReach/Update/Insert.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R15
- **Evidence class:** lean; **host:** local
- **Claims:** ALG-3, ALG-4, ALG-6, ALG-8, ALG-9, ALG-13, COR-1

### R17 - Deletion lemmas (graph theory) [done]

**Objective.** Everything Algorithm 2 relies on, proved on graphs.

1. Self-loop deletion: partition unchanged; reach loses only (x,x), and only if x is a singleton component.
2. S stays strongly connected iff x still reaches y inside S (ALG-5, COR-11 criterion).
3. Locality: SCCs of G-e inside S are the SCCs of subGraph(S) (ALG-12).
4. Lost-set lemma: a lost pair (u,t) has u reaching x and t in R; own vertices of an ancestor component are disjoint from R.
5. Successor decomposition of the new reach of a component; deletion case classification (cases iii-iv).

- **Deliverables:** `formal/SccReach/Update/Delete.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R15
- **Evidence class:** lean; **host:** local
- **Claims:** ALG-3, ALG-4, ALG-5, ALG-6, ALG-12, ALG-20, COR-1, COR-11, COR-14, ALG-24

### R18 - Processing orders (selection rule and DFS postorder) [done]

**Objective.** Justify the order used by the decremental propagation (ALG-14, COR-4, E06).

1. Under Inv the selection rule of lines 13/22 always has a candidate on a nonempty set of roots (acyclicity).
2. Any run following the rule processes every successor component before its predecessor.
3. Iterative DFS over predecessor components yields a postorder; reverse postorder is successors-first (the [Tarjan1976] fact) and satisfies the selection rule at every step.

- **Deliverables:** `formal/SccReach/Update/Order.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R14
- **Evidence class:** lean; **host:** local
- **Claims:** ALG-14, A2-6, COR-4
- **Errata:** E06

## P4 - Algorithm 1 (insertion)

### R19 - Algorithm 1 transcribed literally [done]

**Objective.** A line-by-line Lean transcription of AddEdgeReachSCC, cost-instrumented.

1. In SccReach/Defs.lean (exposed): addEdgeLit (choice) G st x y returning (State, Cost); one comment per printed line number; V holds roots and line 17 tests the vertex z literally.
2. Fuel parameter plus a fuel-adequacy theorem under Inv (e.g. weight (n+1)^depth decreases).
3. Line-to-Lean correspondence table in formal/TRANSCRIPTION.md.
4. Evaluate on Appendix A (add (5,3)) and compare with the R03 reference output.

- **Deliverables:** `formal/SccReach/Defs.lean (Algorithm 1)`, `formal/TRANSCRIPTION.md`
- **Gate:** SRC; LEDGER; LEAN; decide/rfl agreement with the R03 Appendix A output
- **Depends on:** R15, R11
- **Evidence class:** lean; **host:** local
- **Claims:** A1-6

### R20 - Algorithm 1: early branches and merge phase [done]

**Objective.** Correctness of lines 1-12.

1. Lines 1-3 (self-loop) and 4-5 (same SCC) give Inv for G+e.
2. After line 12, root/members are the SCC partition of G+e and reach[x_c] is exact; record the intermediate invariant needed by the propagation.

- **Deliverables:** `formal/SccReach/Proof/AddMerge.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R16, R19
- **Evidence class:** lean; **host:** local
- **Claims:** A1-1, A1-2, A1-3, COR-1

### R21 - Algorithm 1: propagation and correctness of the literal algorithm [done]

**Objective.** Theorem addEdgeLit_correct for every valid choice function.

1. Loop invariant for lines 13-17 with the literal visited test (pending and processed roots are ancestors of x_c; processed roots carry their new reach; revisits are idempotent).
2. Completion via the fuel-adequacy theorem.
3. addEdgeLit_correct: Inv G st -> Inv (insertEdge G x y) (addEdgeLit ch G st x y).1 for all valid ch, including an already-present edge.

- **Deliverables:** `formal/SccReach/Proof/AddCorrect.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R20
- **Evidence class:** lean; **host:** local
- **Claims:** A1-4, COR-5

### R22 - Algorithm 1 corrected (root visited test) [done]

**Objective.** addEdgeFix with lp.find(z) notin V; correctness and at-most-once visits.

1. Define addEdgeFix (only line 17 changes); reuse the R21 proof.
2. addEdgeFix_visits_le_one: every root processed at most once (COR-6 corrected).
3. Both algorithms give identical query answers (via R14 uniqueness).

- **Deliverables:** `formal/SccReach/Defs.lean (addEdgeFix)`, `formal/SccReach/Proof/AddFix.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R21
- **Evidence class:** lean; **host:** local
- **Claims:** A1-4, A1-5, A1-6, COR-6
- **Errata:** E04

## P5 - Algorithm 2 (deletion)

### R23 - Algorithm 2 transcribed literally [done]

**Objective.** A line-by-line transcription of RemoveEdgeReachSCC with explicit 'stuck' semantics.

1. removeEdgeLit (choice) (oracle) G st x y : Option (State x Cost); none exactly when a choice at line 13 or 22 has no candidate.
2. Keep the literal S mutation at line 17 and the vertex-based test at line 24.
3. Extend formal/TRANSCRIPTION.md.

- **Deliverables:** `formal/SccReach/Defs.lean (Algorithm 2 literal)`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R19, R17
- **Evidence class:** lean; **host:** local
- **Claims:** A2-7, A2-8

### R24 - Algorithm 2 refuted as printed [done]

**Objective.** Lean theorems for E01-E03.

1. removeEdgeLit_stuck_of_split: whenever the deletion splits the SCC, the literal algorithm is stuck at line 13 (general theorem + Appendix A instance by decide) (E01).
2. removeEdgeMin (line 13 over Q, otherwise literal) violates Inv on Appendix A: component 2 still lists 3 (E02).
3. removeEdgeSeedNew (P seeded with new sub-roots) violates Inv on a concrete example (E03).
4. Set E01-E03 to confirmed-lean with theorem names.

- **Deliverables:** `formal/SccReach/Proof/RemoveRefute.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R23, R03
- **Evidence class:** lean; **host:** local
- **Claims:** A2-3, A2-4, COR-5, APA-7
- **Errata:** E01, E02, E03

### R25 - nuutilaReachSCC contract and a verified oracle [done]

**Objective.** State the subroutine contract (E10) and discharge it.

1. SccReachOracle spec: given S, return the components of subGraph(S) in sink-first order, each with a member root, members, and subreach (paths of length >= 1 inside subGraph(S)).
2. simpleOracle from the R15 closure restricted to S, ordered by |subreach cup members| ascending (sink-first), proved to meet the spec.
3. Record its cost function for R36.

- **Deliverables:** `formal/SccReach/Defs.lean (oracle spec)`, `formal/SccReach/Proof/Oracle.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R17, R18
- **Evidence class:** lean; **host:** local
- **Claims:** ALG-18
- **Errata:** E10

### R26 - Algorithm 2 corrected [done]

**Objective.** Define removeEdgeFix with the minimal fixes F1-F5.

1. F1 line 13 takes components in oracle emission order (equivalently from Q with subreach); F2 save S0 before line 10; F3 after the rebuild loop seed P with the external predecessor components of S0; F4 visited test on lp.find(z); F5 line 22 via DFS reverse postorder from R18.
2. Total function (no Option); succ use documented (E11).
3. Evaluate on Appendix A and compare with offline.

- **Deliverables:** `formal/SccReach/Defs.lean (removeEdgeFix)`
- **Gate:** SRC; LEDGER; LEAN; decide: Appendix A deletion equals offline
- **Depends on:** R24, R25
- **Evidence class:** lean; **host:** local
- **Claims:** ALG-7, A2-7
- **Errata:** E11

### R27 - Corrected Algorithm 2: intact check and rebuild loop [done]

**Objective.** Correctness of lines 5-17 (corrected).

1. Line 8 early return is correct (A2-2).
2. Rebuild loop: processed sub-components get exact members, union-find roots and reach for G-e (sink-first invariant; external successors unchanged).

- **Deliverables:** `formal/SccReach/Proof/RemoveRebuild.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R26
- **Evidence class:** lean; **host:** local
- **Claims:** A2-2, A2-3, A2-8

### R28 - Corrected Algorithm 2: subtraction propagation (non-split case) [done]

**Objective.** Correctness of lines 19-25 when x_c != y_c.

1. Line 23 gives the exact new reach of v provided every successor component already has its final reach (uses R17 lost-set and successor decomposition, R18 order).
2. All ancestors of x_c are processed exactly once; nothing else changes.

- **Deliverables:** `formal/SccReach/Proof/RemovePropagate.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R26
- **Evidence class:** lean; **host:** local
- **Claims:** A2-5, ALG-24

### R29 - Corrected Algorithm 2: split case and main theorem [done]

**Objective.** Theorem removeEdgeFix_correct for every valid choice and every oracle meeting the contract.

1. Propagation after a split, seeded with the external predecessors of S0 and R = reach[x_c] cup {x_c}.
2. Self-loop branch (lines 1-3).
3. removeEdgeFix_correct: Inv G st -> Inv (deleteEdge G x y) (removeEdgeFix ch O G st x y).1; instance with simpleOracle.

- **Deliverables:** `formal/SccReach/Proof/RemoveCorrect.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R27, R28
- **Evidence class:** lean; **host:** local
- **Claims:** A2-1, A2-2, A2-4, A2-5, COR-1, COR-5
- **Errata:** E02

## P6 - Fully dynamic correctness and union-find

### R30 - Fully dynamic correctness and semantic determinism [done]

**Objective.** The headline theorem of the paper.

1. Update = insert x y | delete x y; run a finite list of updates from the empty graph with addEdgeFix/removeEdgeFix.
2. run_inv: Inv holds after every prefix; every query is correct at every point.
3. Semantic determinism: final query answers do not depend on the choice functions, the oracle, or root choices (ABS-2, IMP-2).

- **Deliverables:** `formal/SccReach/Proof/Dynamic.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R22, R29
- **Evidence class:** lean; **host:** local
- **Claims:** ABS-2, IMP-1, IMP-2

### R31 - Union-find refinement [done]

**Objective.** The concrete lp of the paper refines the abstract root map.

1. Parent-array forest; find with path compression; union x y links the root of y under the root of x (argument order); unmerge S resets parents of S.
2. Forest invariant; find returns the abstract root; unmerge is correct when S is a complete set (ALG-1) - optional counterexample for an incomplete set.
3. The algorithms run on the concrete structure produce the same abstract states.

- **Deliverables:** `formal/SccReach/Defs.lean (UnionFind)`, `formal/SccReach/Proof/UnionFind.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R30
- **Evidence class:** lean; **host:** local
- **Claims:** ALG-1, COR-8, ALG-21
- **Errata:** E07

## P7 - Complexity and space

### R32 - Freeze the cost model [done]

**Objective.** One reviewed cost model for every complexity theorem.

1. Finalize Cost in Defs.lean from doc/COST_MODEL_DRAFT.md; make sure every algorithm returns its cost.
2. doc/COST_MODEL.md: each unit, why it matches the paper's accounting, and what is abstracted (hashing, word size).
3. Cross-check: Lean-evaluated costs equal the R05 Python counts on small family members (decide).

- **Deliverables:** `formal/SccReach/Defs.lean (Cost)`, `doc/COST_MODEL.md`
- **Gate:** SRC; LEDGER; LEAN; cross-check theorems pass
- **Depends on:** R05, R31
- **Evidence class:** lean; **host:** local
- **Claims:** INT-14

### R33 - Constant-time cases and query cost [done]

**Objective.** COR-2 and the query part of INT-11/ALG-17; union-find worst case (E07).

1. Self-loop branches cost at most a constant.
2. With a root array, every query costs a constant independent of n.
3. With the paper's union-find, a sequence of Algorithm 1 insertions yields a vertex at find depth n-1, so a single query costs at least n-1 (refutes worst-case O(1)); E07 -> confirmed-lean.

- **Deliverables:** `formal/SccReach/Complexity/Query.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R32
- **Evidence class:** lean; **host:** local
- **Claims:** ABS-1, INT-11, ALG-17, COR-2, COR-8, INT-15
- **Errata:** E07

### R34 - Insertion upper bound [done]

**Objective.** addEdgeFix_cost_le: cost <= C (m + n^2 + n) with explicit C (COR-9, INT-11).

1. Bound merge enumeration, reach unions, predecessor scans and propagation unions separately; sum.
2. State the bound for the root-array variant and, separately, with union-find find costs as an explicit term.

- **Deliverables:** `formal/SccReach/Complexity/InsertUpper.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R32
- **Evidence class:** lean; **host:** local
- **Claims:** ABS-1, INT-11, COR-9

### R35 - Insertion lower bounds [done]

**Objective.** E04 and COR-19 as theorems.

1. addEdgeLit_visits_exponential: for the layered family on 4k+2 vertices and the LIFO choice, at least 2^k root visits (target the exact 2^(k+1)-1); hence no polynomial bound for the literal line 17.
2. Halves family: one insertion adds exactly (n/2)^2 reach pairs and its deletion removes exactly (n/2)^2; any state satisfying Inv must change that many entries.

- **Deliverables:** `formal/SccReach/Complexity/InsertLower.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R32
- **Evidence class:** lean; **host:** local
- **Claims:** A1-5, COR-6, COR-9, COR-19
- **Errata:** E04

### R36 - Deletion upper bound [done]

**Objective.** removeEdgeFix_cost_le: cost <= C (n m + n^2 + n) + oracle cost (COR-7, COR-11, COR-15, A2-6).

1. Intact check cost O(m_S + |S|); rebuild loop O(n^2); DFS order O(m + n); subtraction step bounded by |R| times out-degree per ancestor.
2. Each root processed at most twice overall (COR-7).
3. simpleOracle cost bound; combined unconditional bound.

- **Deliverables:** `formal/SccReach/Complexity/DeleteUpper.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R32
- **Evidence class:** lean; **host:** local
- **Claims:** ABS-1, INT-11, A2-6, COR-7, COR-11, COR-12, COR-14, COR-15, COR-30
- **Errata:** E05, E06

### R37 - Deletion lower bound [done]

**Objective.** E05 as a theorem: O(m + n^2) is false for the deletion step as specified.

1. Layered family (n = 3k+2, m = O(k^2)): evaluating line 23 as printed costs at least k^3.
2. Conclude: there is no C with cost <= C (m + n^2) for all instances; the O(n m) upper bound of R36 is tight for this evaluation.
3. Optional: hub-split family showing Omega(|S| m_S) for set-union closure in the oracle.
4. E05 -> confirmed-lean.

- **Deliverables:** `formal/SccReach/Complexity/DeleteLower.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R36
- **Evidence class:** lean; **host:** local
- **Claims:** ABS-1, INT-11, COR-12, COR-15
- **Errata:** E05

### R38 - Space bounds and set identity [done]

**Objective.** COR-20, COR-22, COR-25, COR-26, REL-11, E16.

1. Sum of member-set sizes = n; sum of reach-set sizes <= n(n+1)/2 with the extremal characterization; loopless maximum n(n-1)/2 + 1; transitive tournament exactly n(n-1)/2.
2. A - union S = A - union (A cap S).
3. Optional: reverse index changes equal forward changes (COR-26).

- **Deliverables:** `formal/SccReach/Complexity/Space.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R14
- **Evidence class:** lean; **host:** local
- **Claims:** REL-11, COR-20, COR-22, COR-25, COR-26
- **Errata:** E16

## P8 - Appendices and remaining claims

### R39 - Appendix A in Lean [done]

**Objective.** Figures 2-4 and the Appendix A narrative checked by evaluation.

1. Encode the Figure 2 graph and the published labels; prove they equal the offline state up to root naming (decide).
2. addEdgeLit on (5,3) yields the Figure 3 labels; the published Figure 3 edge list differs from the graph exactly by 1->3 (E14).
3. Figure 4 equals simpleOracle on subGraph(S) after the deletion; removeEdgeFix equals offline; component 9 is not reached from {5,6,7} (E15); merge test is reaching component 7.

- **Deliverables:** `formal/SccReach/Appendix/ExampleA.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R26, R24
- **Evidence class:** lean; **host:** local
- **Claims:** APA-1, APA-2, APA-3, APA-4, APA-5, APA-6, APA-7
- **Errata:** E02, E14, E15

### R40 - Appendix B: insertion batching [done]

**Objective.** APB-2, APB-6, APB-7, APB-10.

1. Filtering self-loops (applied separately) and intra-SCC insertions is sound.
2. Condensation commutes with batch insertion: SCCs and reach of G + A are obtained from the condensation plus the mapped edges (method 1).
3. Merges are confined to components reachable from the batch endpoints (method 2).
4. Stale reachability can miss a merge (counterexample).

- **Deliverables:** `formal/SccReach/Appendix/BatchInsert.lean`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** R16, R15
- **Evidence class:** lean; **host:** local
- **Claims:** APB-2, APB-6, APB-7, APB-10

### R41 - Appendix B: deletion and intermixed batching [done]

**Objective.** APB-4, APB-8, APB-9, APB-13, E20-E22.

1. Components with no deleted internal edge stay strongly connected (method 1 collapse is valid); batch locality and lost-set lemmas (method 2).
2. Filter checked in the post-batch graph is sound; per-edge filtering is unsound (E20 counterexample, decide).
3. Netting theorem for valid sequences; counterexample without validity (E21); self-loop deletions must still be applied (E22).

- **Deliverables:** `formal/SccReach/Appendix/BatchDelete.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R17, R15
- **Evidence class:** lean; **host:** local
- **Claims:** APB-4, APB-8, APB-9, APB-13
- **Errata:** E20, E21, E22

### R42 - Appendix C and remaining introduction claims [done]

**Objective.** APC-2, APC-3, APC-5, REL-8, REL-12, REL-16, INT-10, E17, E25.

1. More than n(n-1)/2 distinct edges force a non-trivial SCC; n^2/2 > n(n-1)/2.
2. Reverse-order deletion visits only prefix graphs, so rootedness (APC-5) is kept.
3. Virtual root: a fresh vertex with edges to all vertices is a trivial SCC and changes no SCC or reachability among old vertices.
4. Insertion coarsens the SCC partition; the SCC count never increases; the non-trivial vertex set never shrinks (E17).
5. Strong bridge: deletion increases the SCC count only for an intra-SCC edge.
6. Optional: all-sources DFS closure is correct with cost O(n(n+m)) (REL-12).

- **Deliverables:** `formal/SccReach/Appendix/RandomGraphs.lean`, `formal/SccReach/Misc/Intro.lean`
- **Gate:** SRC; LEDGER; LEAN; ERRATA
- **Depends on:** R13a, R16
- **Evidence class:** lean; **host:** local
- **Claims:** INT-10, REL-8, REL-12, REL-16, APC-2, APC-3, APC-5
- **Errata:** E17

## P9 - Closure, packaging, errata, release

### R43 - Coverage closure [done]

**Objective.** No claim and no erratum left open.

1. Give every INFORMAL claim its rationale; settle E23.
2. Set every claim to a terminal status with its Lean declaration, audit file, or rationale.
3. Generate audit/COVERAGE.md (claim -> Lean declaration / audit / rationale; erratum -> evidence).

- **Deliverables:** `claims.json (closed)`, `errata/errata.json (no candidates)`, `audit/COVERAGE.md`
- **Gate:** SRC; LEDGER; python -I sccreach/tools/plan_tool.py --check --closure; LEAN; ERRATA
- **Depends on:** R30, R33, R34, R35, R36, R37, R38, R39, R40, R41, R42, R04, R06, R07, R08
- **Evidence class:** audit; **host:** local
- **Claims:** INT-8, INT-9, INT-12, REL-15, ALG-2, ALG-11, ALG-15, COR-10, COR-13, COR-16, COR-17, COR-18, COR-21, COR-23, COR-24, COR-27, COR-29, EXP-6, CON-1, APB-1, APB-3, APB-5, APB-11, APB-12, APC-4, APC-6, INT-16, INT-17, REL-22, REL-23, ALG-22, COR-31, COR-32, CON-2, CON-3, APB-14, APB-15, APB-16, APC-7
- **Errata:** E23

### R44 - Challenge and Solution [done]

**Objective.** The auditable Palomar surface.

1. gen_challenge.py builds Challenge.lean from Defs.lean plus the headline statements (with sorry) and plain-language docstrings citing paper section/page and errata.
2. Solution.lean proves each headline statement from the development; comparator.json lists every compared theorem and definition.
3. Budget: <= 1000 lines hard, target <= 600. If over budget, split into two entries (correctness; complexity and errata) and record the decision.

- **Deliverables:** `formal/Challenge.lean`, `formal/Solution.lean`, `formal/comparator.json`, `formal/tools/gen_challenge.py`
- **Gate:** SRC; LEDGER; LEAN; Challenge within limits
- **Depends on:** R43, R10
- **Evidence class:** lean; **host:** local

### R45 - Mechanical gates [done]

**Objective.** Pass everything Palomar checks mechanically.

1. Comparator (with nanoda replay) on the full project, on .111 or .78 under a cgroup cap if needed; fetch logs.
2. Axiom audit, module headers, line caps, no forbidden tokens, clean build from a fresh clone of the export tree.

- **Deliverables:** `evidence/R45/*.log`, `formal/PALOMAR_NOTES.md (results)`
- **Gate:** SRC; LEDGER; LEAN; comparator PASS
- **Depends on:** R44
- **Evidence class:** lean; **host:** server

### R46 - formalization.yaml and documentation [done]

**Objective.** Metadata and an honest scope statement.

1. formalization.yaml (v0.4): project, authors, responsible maintainers, classification (cs.DS; 68R10, 68W27, 05C20, 05C85, 68Q25 - confirm), sources (the AMI paper: relationship formalizes/adapts, author_endorsement participated), automation, fidelity.divergences (every correction with its erratum), review, alignment.statements generated from claims.json.
2. Validate against the schema; README for the export (scope, what is corrected, how to build).
3. LICENSE is a user decision - leave a placeholder and record it in HANDOFF.

- **Deliverables:** `formal/formalization.yaml`, `formal/README.md`
- **Gate:** SRC; LEDGER; schema validation passes
- **Depends on:** R45
- **Evidence class:** doc; **host:** local

### R47 - Independent fidelity and vacuity audit [done]

**Objective.** A fresh agent with no prior context audits the statements.

1. Read only Challenge.lean, formalization.yaml and the published paper; for each headline statement judge fidelity to the cited claim (or to the stated correction).
2. Check non-vacuity: witness theorems that Inv is satisfiable, valid choice functions and oracles exist, and every family in a lower bound is a genuine instance.
3. Each finding becomes a new round (R47a, R47b, ...) before R48.

- **Deliverables:** `audit/FIDELITY_AUDIT.md`
- **Gate:** SRC; LEDGER; no unresolved finding
- **Depends on:** R46
- **Evidence class:** audit; **host:** local

### R48 - Final errata document [done]

**Objective.** The errata TeX/PDF the user can use.

1. Turn off the candidates appendix; every erratum is confirmed-* or rejected.
2. Each entry cites its Lean theorem names (or audit file) and the formal tree hash.
3. Typeset corrected Algorithms 1-2 in the appendix (algorithmicx), matching the Lean definitions.
4. Proofread against the published PDF; build the PDF.

- **Deliverables:** `errata/sccreach_errata.tex`, `errata/sccreach_errata.pdf`
- **Gate:** SRC; LEDGER; ERRATA; no candidate errata remain
- **Depends on:** R47
- **Evidence class:** doc; **host:** local

### R49 - Release bundle and user decisions [done]

**Objective.** Everything ready for a standalone public repository; stop for the user.

1. tools/export.py writes a standalone tree (formal/ as repository root, LICENSE placeholder) - required because Palomar checks every .lean file in the submitted repository and dyngraph contains non-module Lean files.
2. Clean-clone build and comparator run of the export on a server; manifests with hashes; RELEASE_READINESS.md.
3. Stop. User decisions: licence, public GitHub repository, Palomar submission, sending the errata to the journal. No external action without explicit approval.

- **Deliverables:** `tools/export.py`, `export/ (generated)`, `RELEASE_READINESS.md`
- **Gate:** SRC; LEDGER; clean-clone build and comparator PASS on the export
- **Depends on:** R48
- **Evidence class:** doc; **host:** server

## PX - Optional extensions (only on user request, after R49 or explicitly interleaved)

### X01 - Port and verify sccreach.py insertion (with pruning) [done]

**Objective.** Prove do_inc_reach_scc correct, including its 'ycomp in reach[v]' pruning.

- **Depends on:** R30

### X02 - Port and verify or refute sccreach.py deletion (reachFrom) [done]

**Objective.** Prove do_dec_reach_scc correct or give a Lean counterexample.

- **Depends on:** R30, R04

### X03 - Port and verify nuutila_reach_scc [done]

**Objective.** Show the released Nuutila implementation meets the oracle contract.

- **Depends on:** R25
- **Claims:** ALG-18

### X04 - Port and verify the batch implementations [done]

**Objective.** do_inc_batch_reach_scc and do_dec_batch_reach_scc against Appendix B.

- **Depends on:** R40, R41
- **Errata:** E28

### X05 - Union by rank with inverse-Ackermann bound [done]

**Objective.** Formalize the corrected union-find claim (heavy).

- **Depends on:** R31
- **Errata:** E07

### X06 - Closure reduction for split deletions [done]

**Objective.** Lean reduction: a split deletion forces the closure of an arbitrary DAG (context for E05).

- **Depends on:** R37
- **Errata:** E05

### X07 - Iterative nuutila_reach_scc machine and its simulation of the recursive model [done]

**Objective.** Transcribe the released explicit-stack loop as a small-step machine, prove it halts and equals the recursive model for every key order, covering subg=None and the full-succ call shape; differential test against the released function.

- **Depends on:** X03
- **Claims:** ALG-18

### X08 - Machines for visited, reachFrom and check_reach in the released deletion [done]

**Objective.** Replace the specification stand-ins VisIn/RFSpec/Reaches of DecRun by transcribed worklist and memoised-DFS machines proved to meet them.

- **Depends on:** X02, X07

### X09 - Port and verify or refute the released decremental batch [done]

**Objective.** Prove do_dec_batch_reach_scc correct or give a Lean counterexample (X04 left it test-validated only).

- **Depends on:** X04, X08

### X10 - Kernel-level definition match and fidelity re-audit of the Palomar files [done]

**Objective.** Check every Challenge.lean definition against the library by a kernel-level rfl check, and re-audit every formalization.yaml alignment statement against the paper and the Lean text.

- **Depends on:** X09

## P10 - Extension rounds (X-series): ports, cost, release refresh

### X11 - Inverse-Ackermann amortized bound for union by rank with path compression [done]

**Objective.** Prove (3 alpha n + 5) k nodes for k finds/unions (Ackermann, AmortSums, AmortUF).

1. Prove (3 alpha n + 5) k nodes for k finds/unions (Ackermann, AmortSums, AmortUF).

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X10
- **Evidence class:** lean; **host:** server

### X12 - Union-find cost in the dynamic bound [done]

**Objective.** Cost counters ufu/unm/rops; dynamic_uf_time and dynamic_time_tau.

1. Cost counters ufu/unm/rops; dynamic_uf_time and dynamic_time_tau.

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X11
- **Evidence class:** lean; **host:** server

### X13 - Reverse reachability index cost (COR-26) [done]

**Objective.** State.rev, repair count, rops bounds.

1. State.rev, repair count, rops bounds.

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X12
- **Evidence class:** lean; **host:** server

### X14 - All-sources DFS closure cost (REL-12) [done]

**Objective.** Counted worklist search from every node, O(n^2+nm).

1. Counted worklist search from every node, O(n^2+nm).

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X10
- **Evidence class:** lean; **host:** server

### X15 - Nuutila inner-loop cost divergence [done]

**Objective.** mergeLoopC: r(r+1)/2 tests for r distinct successor components; divergence D11.

1. mergeLoopC: r(r+1)/2 tests for r distinct successor components; divergence D11.

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X10
- **Evidence class:** lean; **host:** server

### X16 - Batch decremental cost (decision) [done]

**Objective.** Batch cost claims (APB-1/11/12/15) kept classified-informal design goals; DecRunB cost not formalized.

1. Batch cost claims (APB-1/11/12/15) kept classified-informal design goals; DecRunB cost not formalized.

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X09
- **Evidence class:** lean; **host:** server

### X17 - Release refresh [done]

**Objective.** Claims, Challenge (unionfind_amortized, dynamic_uf_time), yaml, errata E07, clean-clone, Comparator, DefMatch.

1. Claims, Challenge (unionfind_amortized, dynamic_uf_time), yaml, errata E07, clean-clone, Comparator, DefMatch.

- **Deliverables:** `formal/SccReach`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X11, X12, X13, X14, X15
- **Evidence class:** lean; **host:** server

### X18 - Oracle and batch cost, erratum E29 [done]

**Objective.** Machine bound for the oracle (repaired Nuutila, E29 source fix), counted MemoDFS, decremental batch cost DecRunBC.cost_le; errata, claims, yaml, release refresh.

1. E29 source fix and differential test (evidence/X18)
2. NuutilaWork, OracleCost, MemoDFSCost, LoopsCost, BatchCost
3. errata/claims/yaml/docs, clean-clone, Comparator, DefMatch

- **Deliverables:** `formal/SccReach`, `sccreach.py`, `errata/errata.json`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X17
- **Evidence class:** lean; **host:** server
- **Claims:** COR-12, APB-1
- **Errata:** E29

### X19 - Incremental batch repair (E28), cost, offline reference [done]

**Objective.** Minimal repair of do_inc_batch_reach_scc in the repository sccreach.py, correctness, totality and cost in Lean for both fullrebuild variants, offline recomputation reference; E28 rewritten.

1. repair and differential test (evidence/X19)
2. IncBatch1-7 correctness and totality
3. IncBatchCost1-6 and OfflineCost
4. errata/claims/yaml/docs, clean-clone, Comparator, DefMatch

- **Deliverables:** `formal/SccReach`, `sccreach.py`, `errata/errata.json`
- **Gate:** SRC; LEDGER; LEAN
- **Depends on:** X18
- **Evidence class:** lean; **host:** server
- **Claims:** APB-1, APB-3, APB-6, APB-7
- **Errata:** E28

## Gate templates

- **SRC**: `python -I sccreach/tools/source_manifest.py --verify`
- **LEDGER**: `python -I sccreach/tools/plan_tool.py --check --render`
- **LEAN**: `cd sccreach/formal; python ../../lnf/formal/tools/memory_exec.py --stats .lake/<round>_memory.json -- lake build; python -I tools/check.py`
- **ERRATA**: `python -I sccreach/tools/render_errata.py --build   (after R02)`
- **PY**: `python -I <script> with all paths passed as arguments; one local job at a time`
