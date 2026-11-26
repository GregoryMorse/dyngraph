# Dynamic reducible LNF -- review artifact

The implementation, experiment drivers, validation evidence, and data needed
to rerun the results of *Fully Dynamic Maintenance of Loop Nesting Forests in Reducible Flow Graphs*. Manuscripts and bibliographies are
distributed separately and are deliberately excluded. The fast verification tiers rerun out of the box in minutes and must reproduce their counts digit-for-digit; the multi-hour exhaustive tiers, the benchmark tables, and the full real-CFG corpus are certified by the unedited transcripts in `lnf/audit/logs/` (provenance in `lnf/audit/logs/README.md`) and are fully reproducible from a checkout of the public repository. File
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

    python lnf/run_red_artifact.py

Add `--big` for the largest benchmark sizes quoted in the paper (slower).
Suite drivers use fixed seeds and print exact operation counts; the expected
totals are stated in the manuscript's experimental section and should be
reproduced digit-for-digit (timings vary with hardware; counts do not).

Individual steps (all invoked by the runner):

    python lnf/audit/model_boundary.py      # multi-source regression corpus (all PASS)
    python lnf/audit/exhaustive_small.py    # exhaustive n<=4: every labeled digraph, both pipelines
    python lnf/audit/exhaustive_noniso.py   # exhaustive CFG classes to n=5 (--simple for the fast variant)
    python lnf/audit/exhaustive_labeled_red.py 5   # labeled reducible single-source suite (6 for the full n=6 run, hours)
    python lnf/audit/bench_red_local.py     # local-edit table
    python lnf/audit/bench_red_realcfg.py   # real-CFG table (needs cfgs/)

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
- `lnf/lnf_views.py` -- import dependency of the lnf_all facade
- `lnf/lnf_all.py` -- facade module (used by the model-boundary driver)
- `lnf/run_red_artifact.py` -- one-command reproduction of every paper number
- `lnf/lnf_bench.py` -- benchmark helpers (quadratic family driver)
- `lnf/audit/bench_red_local.py` -- local-edit benchmark: dynamic vs recompute (paper Table 2)
- `lnf/audit/bench_red_realcfg.py` -- real-CFG replay + toggles, probe-rejecting driver (paper Table 3)
- `lnf/audit/shrink_driver.py` -- replay/minimizer used by the regression corpus
- `lnf/audit/model_boundary.py` -- minimized multi-source counterexample regression corpus, all PASS (paper Section 2)
- `lnf/audit/exhaustive_small.py` -- exhaustive suite: EVERY labeled digraph incl. multi-source, n<=4, both pipelines
- `graph_enum.py` -- isomorph-free CFG enumeration entry point (shim over the rfg_enum package below): exact counts, T1/T2 axis, election reducibility, OEIS programs
- `lnf/audit/exhaustive_noniso.py` -- exhaustive suite: every CFG isomorphism class to n=5, both pipelines, T1/T2 reducibility axis
- `lnf/audit/exhaustive_labeled_red.py` -- exhaustive suite: every labeled reducible single-source digraph, n<=6 (S(6)=2,274,106 graphs), both pipelines
- `lnf/make_lnf_artifact_common.py` -- shared packaging machinery
- `lnf/make_lnf_artifact_red.py` -- this script
- `lnf/audit/logs/README.md` -- per-transcript provenance: command, code state, platform, final counts (repository path `lnf/audit/logs/README_red.md`)
- `lnf/audit/logs/bench_red_local.log` -- certified transcript behind paper Table 2 (local-edit benchmark sweep)
- `lnf/audit/logs/bench_red_realcfg.log` -- certified transcript behind paper Table 3 (full 200-CFG corpus replay + toggles)
- `lnf/audit/logs/run_red_artifact_big.log` -- certified transcript of the full --big runner: Table 1 suites, n=5 CFG-class (4,057,656 replays) and n=6 labeled (9,096,316 replays) exhaustive tiers, zero failures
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
