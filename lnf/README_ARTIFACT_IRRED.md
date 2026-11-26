# Dynamic irreducible LNF -- review artifact

The implementation, experiment drivers, validation evidence, and data needed
to rerun the results of *Dynamic Maintenance of Loop Nesting Forests in Irreducible Flow Graphs*. Manuscripts and bibliographies are
distributed separately and are deliberately excluded. The fast verification tiers rerun out of the box in minutes and must reproduce their counts digit-for-digit; the multi-hour exhaustive tiers and the frozen-sample real-CFG experiment (which needs the full six-binary corpus of the public repository -- the sample manifest `lnf/audit/samples/irred_realcfg_sample.tsv` pins its exact universe) are certified by the unedited transcripts in `lnf/audit/logs/` and are fully reproducible from a repository checkout. File
inventory at the bottom.

## Environment, license, and source repository

Produced with CPython 3.14.5 on Windows-11-10.0.26200-SP0.
Pure standard library -- no third-party dependencies (matplotlib is imported
only by timing helpers this artifact never calls).
License: MIT (see `LICENSE`, covering every file in this artifact).
Source repository: https://github.com/GregoryMorse/dyngraph -- the
authoritative home of the implementation, the audit drivers, and the FULL
real-CFG corpus.

## Layout

The audited implementation is the `lnf/` package; `lnf.py` at the root is the
FROZEN pre-audit legacy monolith, included only because `cfg.py` imports it
(and for diffing against the audited package). The
`lnf/audit/` scripts are the experiment drivers. `cfgs/` contains the
redistributable open-source subset of the real-CFG corpus (smbd, vsftpd);
the full corpus (including sanitized Windows-binary CFGs: kernel32.dll,
user32.dll, explorer.exe, and sendmail) is tracked in `cfgs/` of the source
repository above -- point `CFG_DIR` at a checkout to reproduce the exact
paper buckets, which sample across all six binaries.

## Reproduce every number in the paper (one command)

    python lnf/run_irred_artifact.py

Add `--big` for the largest benchmark sizes quoted in the paper (slower).
Suite drivers use fixed seeds and print exact operation counts; the expected
totals are stated in the manuscript's experimental section and should be
reproduced digit-for-digit (timings vary with hardware; counts do not).

Individual steps (all invoked by the runner; --big tiers noted):

    python lnf/audit/exhaustive_small.py      # exhaustive 2<=n<=4: every labeled digraph, both pipelines, D3' checked
    python lnf/audit/exhaustive_noniso.py     # exhaustive CFG classes, 2<=n<=5 (--simple for the fast variant)
    python lnf/audit/negative_checks.py       # seeded corruptions each checker must reject
    python lnf/audit/probe_body_identity.py   # body-identity + localization closed forms
    python lnf/audit/count_irred_suites.py    # random-suite operation counts (40,000 / 24,910)
    python lnf/audit/check_wei_collapse.py 4 50000  # Wei et al. oracle = marking collapse (headers, types, records)
    python -c "import sys; sys.path[:0]=['lnf','.']; import lnf_bench; lnf_bench.bench_random([400])"  # dense churn
    python lnf/audit/probe_repair_pass.py     # repair-pass closed forms (R-round foundations)
    python lnf/audit/probe_kstar.py           # identification-clause corner (--big: the paper's census)
    python lnf/audit/probe_fallback.py        # certified fallback vs optimized fast path, both oracle-checked
    python lnf/audit/probe_reentry_family.py  # record-incidence family (paper cost analysis)
    python lnf/audit/probe_propagate_family.py# propagate-rescan family (paper cost analysis)
    python -c "import sys; sys.path[:0]=['lnf','.']; import lnf_views; lnf_views.verify_dyn_lnf_views(None)"
    python lnf/audit/verify_driver.py lnf_all irr 0 20 100 0,...,7   # wide battery (--big: 32 suites)
    python lnf/audit/model_boundary.py        # multi-source regression corpus (all PASS)
    python lnf/audit/bench_irr_realcfg.py     # frozen-sample real-CFG section (needs the full corpus;
                                              # the runner skips it cleanly on the bundled subset)

Quick tier (minutes):  python lnf/run_irred_artifact.py
Full tier (hours):     python lnf/run_irred_artifact.py --big

Every replay and timing exercises the Python implementation, whose drivers
still run the earlier repair tail; the manuscript's listings and the Lean
development cover the restructured algorithm of record. The measurements
are historical measurements of the Python implementation (see
lnf/audit/logs/README.md, "Scope of these measurements").

The manuscript and its bibliography are distributed separately from this
code-and-data artifact. No LaTeX installation is needed for reproduction.

## Version

git commit 56f84426d6a58c782bfaa7dae4c0610f2b6535cf (every packaged tracked file is clean at this commit; per-file SHA-256 in MANIFEST.sha256)

## Files

- `LICENSE` -- MIT license covering every file in this artifact
- `graph.py` -- Tree, DisjointSet, digraph utilities, random generators, real-CFG loader
- `dfs.py` -- fully dynamic DFS backend (edge classification, incremental/decremental repair)
- `dominators.py` -- dominator algorithms incl. the DJ-graph updates the LNF-driven verifier drives
- `sccreach.py` -- Tarjan SCC (used by the Steensgaard oracle and derivations)
- `cfg.py` -- Digraph convenience wrapper (import dependency of dfs/dominators/sccreach)
- `bfs.py` -- BFS layer (import dependency of cfg.py only; not exercised)
- `lnf.py` -- FROZEN legacy monolith: import dependency of cfg.py, kept for diffing; the audited implementation is the lnf/ package
- `lnf/lnf_common.py` -- LNF state: constants, init, node ops
- `lnf/lnf_red.py` -- reducible incremental/decremental maintenance (companion paper's algorithms)
- `lnf/lnf_irred.py` -- Havlak core with re-entry records: inc/dec + reparenting pass
- `lnf/lnf_offline.py` -- offline oracles: Tarjan, Havlak, Wei et al., reduced Havlak, SGL, Steensgaard, refined
- `lnf/lnf_verify.py` -- oracle-checked suites, invariants checker, dedicated drivers, dominator verifier
- `lnf/SPECLNF.md` -- design spec, audit, milestones, and complete defect/finding log
- `lnf/lnf_views.py` -- derived forests (reduced Havlak, Steensgaard, SGL, refined) + canonicity probe
- `lnf/lnf_tests.py` -- reference papers' worked-example tests incl. the refined-Havlak split examples
- `lnf/lnf_all.py` -- facade module (used by the audit drivers)
- `lnf/run_irred_artifact.py` -- one-command reproduction of every paper number
- `lnf/lnf_bench.py` -- ablation (hints off/on) and quadratic-family benchmarks (paper Sections 5, 8)
- `lnf/audit/exhaustive_small.py` -- exhaustive suite: EVERY labeled digraph incl. multi-source, 2<=n<=4 (paper Table 1)
- `graph_enum.py` -- isomorph-free CFG enumeration entry point (shim over the rfg_enum package below)
- `lnf/audit/exhaustive_noniso.py` -- exhaustive suite: every CFG isomorphism class at 2<=n<=5, both pipelines, T1/T2 reducibility axis (paper Table 1)
- `lnf/audit/probe_reentry_family.py` -- record-incidence family: R = d*k^2 measured, single-update Omega(|Delta R|) churn (paper cost analysis)
- `lnf/audit/probe_propagate_family.py` -- propagate-rescan family: X_rec = p*q examinations exceed n+m+R (paper Prop. rescan)
- `lnf/audit/negative_checks.py` -- seeded-corruption negative tests: every checker must reject each corruption
- `lnf/audit/probe_body_identity.py` -- closed-form machine checks: body identity + insertion/deletion localization (paper Lemmas/Corollaries/Theorems), incl. the re-examination witness and per-class deletion coverage
- `lnf/audit/check_wei_collapse.py` -- oracle cross-check: Wei et al.'s new_algo_loops against a direct transcription of the marking collapse (headers, types, re-entry records), every labeled digraph n<=4 plus 50,000 seeded digraphs per n=5..8
- `lnf/audit/probe_repair_pass.py` -- repair-pass closed forms: set-only locality, restructuring localization both sides (sharp deletion form), contract clauses D5/D6, Phase-1 candidate completeness, per-phase detachment/rebuild/lift forms, B-fire/candidate-interval lemmas, sink-theorem and trichotomy checks, stale witness classes (paper repair-pass theorems)
- `lnf/audit/probe_kstar.py` -- identification-clause corner (paper thm:r4 remark): adversarial stage-tower families, k*-switch census, full pointer canonicity, claim-target exactness
- `lnf/audit/probe_fallback.py` -- certified recomputation fallback (paper thm:fallback): replays every sequence through BOTH the optimized and the fallback variant, per-op oracle checks + variant state equality + restructuring timings
- `lnf/audit/count_irred_suites.py` -- operation counts of the two random suites (paper Table 1: 40,000 arbitrary-order, 24,910 interleaved), wrapping the unchanged lnf_verify drivers
- `lnf/audit/bench_irr_realcfg.py` -- real-CFG replay + toggles over the FROZEN sample (paper Section 8)
- `lnf/audit/samples/irred_realcfg_sample.tsv` -- frozen real-CFG sample: sha256 + path of every selected topology file, in replay order
- `lnf/audit/samples/README.md` -- sample provenance: exporter, binaries, sanitization, resampling policy
- `lnf/audit/logs/README.md` -- per-transcript provenance: command, code state, platform, final counts (repository path `lnf/audit/logs/README_irred.md`)
- `lnf/audit/logs/run_irred_artifact_big.log` -- certified transcript of the full --big runner (paper Table 1 and every exhaustive tier)
- `lnf/audit/logs/bench_irr_realcfg.log` -- certified transcript of the frozen-sample real-CFG experiment (paper Section 8 numbers)
- `lnf/audit/logs/run_irred_artifact_quick_check.log` -- transcript of the default-tier runner (source of the 32,404 self-loop-free n=5 class count quoted in the paper)
- `lnf/audit/logs/check_wei_collapse.log` -- transcript of the Wei et al. oracle cross-check (266,066 graphs, zero mismatches)
- `lnf/audit/logs/count_irred_suites.log` -- transcript of the random-suite operation counts (40,000 and 24,910; paper Table 1)
- `lnf/audit/logs/bench_dense_churn.log` -- transcript of the dense random churn benchmark (n=400, three seeds; paper Section 8 performance boundaries)
- `lnf/audit/verify_driver.py` -- parameterized oracle-suite driver
- `lnf/audit/shrink_driver.py` -- replay/minimizer used by the regression corpus
- `lnf/audit/model_boundary.py` -- minimized multi-source counterexample regression corpus, all PASS (paper Section 2.3)
- `lnf/make_lnf_artifact_common.py` -- shared packaging machinery
- `lnf/make_lnf_artifact_irred.py` -- this script
- `rfg_enum/__init__.py` -- rfg_enum package init (graph_enum.py is a shim over it)
- `rfg_enum/core.py` -- enumeration/counting core: isomorph-free CFG generator, T1/T2 oracle, exact counts
- `rfg_enum/definitions.py` -- family definitions facade
- `rfg_enum/enumeration.py` -- generator facade
- `rfg_enum/all_valid.py` -- all-valid family facade
- `rfg_enum/some_valid.py` -- some-valid family facade
- `rfg_enum/labeled_recurrence.py` -- labeled recurrence facade
- `rfg_enum/equivariant_recurrence.py` -- equivariant (Burnside) recurrence facade
- `rfg_enum/election_reducibility.py` -- election-reducibility facade
- `rfg_enum/reducibility_oracles.py` -- reducibility oracle facade
- `rfg_enum/oeis.py` -- OEIS sequence program facade
- `rfg_enum/verification.py` -- counting verification facade
- `rfg_enum/s_core_degree_tables.json` -- small disk cache: degree-refined s-core tables
- `rfg_enum/ff_asm_tables.json` -- small disk cache: level-assembly tables
- `rfg_enum/README.md` -- package overview
- `rfg_enum/PROVENANCE.md` -- how every table/count was produced and checked
- `cfgs/{smbd,vsftpd}/*.gdl` -- open-source real-CFG corpus subset (1504 files)
