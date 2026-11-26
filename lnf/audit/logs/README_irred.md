# Certified run transcripts -- irreducible manuscript

Each file named below is the unedited stdout transcript of one run quoted in
the irreducible manuscript, and every one of them ships in this artifact.
Timings are hardware-dependent and are not expected to reproduce exactly;
every operation/graph/replay **count** is deterministic and must reproduce
digit-for-digit. The drivers named below are packaged in this artifact and
hashed in `MANIFEST.sha256`.

## run_irred_artifact_big.log  (paper Table 1 and all exhaustive tiers)

- Command: `python lnf/run_irred_artifact.py --big`
- Platform: Windows 11 10.0.26200, CPython 3.14.5, Intel64 Family 6 Model
  183 (Raptor Lake); multi-hour wall on a busy workstation (the n=5
  class tier alone reports 4,863 s)
- Code state: every module the runner replays is byte-identical to the git
  blobs of commit `ca5cea17` (verify via `MANIFEST.sha256`). Every commit
  after `ca5cea17` in the packaged tree -- through the version named in the
  artifact README's certificate -- changes only packaging scripts,
  documentation, manuscript text, and the spec log: no replay-relevant
  module changed
- Contents: arbitrary-order and interleaved suites, the exhaustive fixed-V
  labeled suite 2<=n<=4 (16+512+65,536 digraphs, 46+1,952+261,560 replays),
  the full n=5 CFG-isomorphism-class suite (1,014,416 classes, 4,057,656
  replays), the T1/T2 cross-validation at n=4 (38,912 entry-connected
  labeled digraphs), the seeded-corruption negative checks (10/10
  rejected), the body-identity and repair-pass closed-form probes (all
  tiers exact, including the climb-fire and final-pointer clauses), the
  identification-clause census (187,560 deletions, 512,196 innermost
  switches, 114,803 into value-unchanged stages: 772 claimed-ph3 /
  101,067 lifted-ph4 / 12,964 no-reparent), the certified-fallback driver
  (11,600 ops through BOTH variants, per-op oracle-checked, state-equal
  throughout), the cost-analysis families, the counting-formula machine
  checks, views + canonicity at the full tier (24,910 states), dynamic
  dominators (4,811 insertions + 3,823 deletions), the 16-case multi-source
  regression corpus, the wide fuzz battery (32/32 suites at n=20), the
  ablation and adversarial-quadratic benchmarks, the refined-Havlak
  examples, and the full frozen-sample real-CFG replay (80 CFGs, 4,196
  insertions, 1,685 operations oracle-checked per-op) -- zero failures
  throughout

## run_irred_artifact_quick_check.log  (default tier)

- Command: `python lnf/run_irred_artifact.py` (default tier, no `--big`)
- Committed 2026-08-30 (`058d49517e`; moved to `lnf/audit/logs/` in `c527b9f7e1`), from the
  runner of that date, which called the two random suites directly rather than through
  `count_irred_suites.py`
- Contents: the default tiers of every section, including the complete self-loop-free n = 5
  CFG-class family (32,404 classes, 8,773 reducible, 129,614 replays), which is the source of
  the paper's 32,404 figure; zero failures

## bench_irr_realcfg.log  (real-CFG section)

- Command: `python lnf/audit/bench_irr_realcfg.py` with `CFG_DIR` pointing at
  the full six-binary corpus of the source repository, replaying the FROZEN
  sample `lnf/audit/samples/irred_realcfg_sample.tsv` (80 files, sha256-pinned;
  see `lnf/audit/samples/README.md` for provenance and resampling policy)
- Platform: Windows 11 10.0.26200, CPython 3.14.5 (same machine as the
  transcript above)
- Final counts: 80 CFGs replayed, 4,196 insertions, 1,685 operations
  oracle-checked per-op (CFGs with <= 40 vertices), every replay ending with
  a full-state oracle comparison; 1 sampled CFG contains irreducible loops;
  buckets n<50: 4.0x, n 50-200: 17.8x, n>200: 18.1x dynamic vs recompute

## check_wei_collapse.log  (oracle cross-check, 2026-11-13)

- Command: `python lnf/audit/check_wei_collapse.py 4 50000`
- Platform: Windows 11 10.0.26200, CPython 3.14.5
- Compares Wei et al.'s `new_algo_loops` with a direct transcription of the
  marking collapse (Definition `def:collapse`): headers, types and re-entry
  records agree on every labeled digraph with n <= 4 (66,066 graphs, self
  edges and multi-source states included) and on 50,000 seeded random
  digraphs for each n = 5..8 (266,066 graphs in total); zero mismatches

## bench_dense_churn.log  (dense random churn, 2026-11-13)

- Command: `python -c "import lnf_bench; lnf_bench.bench_random([400])"`
  (n = 400, m = 3n reachable insertions then arbitrary-order deletions,
  seeds 0-2)
- Platform: Windows 11 10.0.26200, CPython 3.14.5
- Means: insertion 3381.5 us, deletion 4273.4 us, sampled recomputation
  2866.0 us: dynamic maintenance loses to recomputation on this workload

## count_irred_suites.log  (random-suite operation counts, 2026-11-13)

- Command: `python lnf/audit/count_irred_suites.py` (from the repository root)
- Platform: Windows 11 10.0.26200, CPython 3.14.5
- Wraps the unchanged sequence drivers of `lnf_verify` and counts every
  oracle-checked `_lnf_seq_add` / `_lnf_seq_rem` call: arbitrary-order
  deletions (1,000 graphs, n = 10, seed 0) 20,000 + 20,000 = 40,000
  operations; interleaved updates (100 seeds x 300 steps, n <= 9)
  13,502 + 11,408 = 24,910 operations (paper Table 1)

## Scope of these measurements

Every transcript above replays the artifact's Python implementation. Its
update drivers predate the restructured repair pass and still run the
earlier dispatch tail (ancestor scan, record filter, eviction calls); the
manuscript's listings and the Lean development (`lnf/formal`) cover the
restructured algorithm of record. The oracle replays therefore validate
the Python implementation, and the timings (bench_dense_churn.log, the
ablation/Ramalingam figures, bench_irr_realcfg.log) measure that
implementation. They are historical measurements, not measurements of
the restructured drivers. The Python code is not formally verified, and
no interpreter verification is claimed.
