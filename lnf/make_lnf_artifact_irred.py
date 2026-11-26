"""Package the review artifact for the IRREDUCIBLE manuscript.

Usage:  python lnf/make_lnf_artifact_irred.py
Output: artifacts/dynlnf_irred_artifact.zip, plus
        lnf/README_ARTIFACT_IRRED.md (regenerated on every run).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from make_lnf_artifact_common import ROOT_MODULES, LNF_CORE, RFG_ENUM, build

MANIFEST = ROOT_MODULES + LNF_CORE + [
    ("lnf/lnf_views.py",               "derived forests (reduced Havlak, Steensgaard, SGL, refined) + canonicity probe"),
    ("lnf/lnf_tests.py",               "reference papers' worked-example tests incl. the refined-Havlak split examples"),
    ("lnf/lnf_all.py",                 "facade module (used by the audit drivers)"),
    ("lnf/run_irred_artifact.py",      "one-command reproduction of every paper number"),
    ("lnf/lnf_bench.py",               "ablation (hints off/on) and quadratic-family benchmarks (paper Sections 5, 8)"),
    ("lnf/audit/exhaustive_small.py",  "exhaustive suite: EVERY labeled digraph incl. multi-source, 2<=n<=4 (paper Table 1)"),
    ("graph_enum.py",                  "isomorph-free CFG enumeration entry point (shim over the rfg_enum package below)"),
    ("lnf/audit/exhaustive_noniso.py", "exhaustive suite: every CFG isomorphism class at 2<=n<=5, both pipelines, T1/T2 reducibility axis (paper Table 1)"),
    ("lnf/audit/probe_reentry_family.py", "record-incidence family: R = d*k^2 measured, single-update Omega(|Delta R|) churn (paper cost analysis)"),
    ("lnf/audit/probe_propagate_family.py", "propagate-rescan family: X_rec = p*q examinations exceed n+m+R (paper Prop. rescan)"),
    ("lnf/audit/negative_checks.py",   "seeded-corruption negative tests: every checker must reject each corruption"),
    ("lnf/audit/probe_body_identity.py",
     "closed-form machine checks: body identity + insertion/deletion localization (paper Lemmas/Corollaries/Theorems), incl. the re-examination witness and per-class deletion coverage"),
    ("lnf/audit/check_wei_collapse.py",
     "oracle cross-check: Wei et al.'s new_algo_loops against a direct transcription of the marking collapse (headers, types, re-entry records), every labeled digraph n<=4 plus 50,000 seeded digraphs per n=5..8"),
    ("lnf/audit/probe_repair_pass.py",
     "repair-pass closed forms: set-only locality, restructuring localization both sides (sharp deletion form), contract clauses D5/D6, Phase-1 candidate completeness, per-phase detachment/rebuild/lift forms, B-fire/candidate-interval lemmas, sink-theorem and trichotomy checks, stale witness classes (paper repair-pass theorems)"),
    ("lnf/audit/probe_kstar.py",
     "identification-clause corner (paper thm:r4 remark): adversarial stage-tower families, k*-switch census, full pointer canonicity, claim-target exactness"),
    ("lnf/audit/probe_fallback.py",
     "certified recomputation fallback (paper thm:fallback): replays every sequence through BOTH the optimized and the fallback variant, per-op oracle checks + variant state equality + restructuring timings"),
    ("lnf/audit/count_irred_suites.py",
     "operation counts of the two random suites (paper Table 1: 40,000 arbitrary-order, 24,910 interleaved), wrapping the unchanged lnf_verify drivers"),
    ("lnf/audit/bench_irr_realcfg.py", "real-CFG replay + toggles over the FROZEN sample (paper Section 8)"),
    ("lnf/audit/samples/irred_realcfg_sample.tsv",
     "frozen real-CFG sample: sha256 + path of every selected topology file, in replay order"),
    ("lnf/audit/samples/README.md",   "sample provenance: exporter, binaries, sanitization, resampling policy"),
    ("lnf/audit/logs/README_irred.md",
     "per-transcript provenance: command, code state, platform, final counts",
     "lnf/audit/logs/README.md"),
    ("lnf/audit/logs/run_irred_artifact_big.log",
     "certified transcript of the full --big runner (paper Table 1 and every exhaustive tier)"),
    ("lnf/audit/logs/bench_irr_realcfg.log",
     "certified transcript of the frozen-sample real-CFG experiment (paper Section 8 numbers)"),
    ("lnf/audit/logs/run_irred_artifact_quick_check.log",
     "transcript of the default-tier runner (source of the 32,404 self-loop-free n=5 class count quoted in the paper)"),
    ("lnf/audit/logs/check_wei_collapse.log",
     "transcript of the Wei et al. oracle cross-check (266,066 graphs, zero mismatches)"),
    ("lnf/audit/logs/count_irred_suites.log",
     "transcript of the random-suite operation counts (40,000 and 24,910; paper Table 1)"),
    ("lnf/audit/logs/bench_dense_churn.log",
     "transcript of the dense random churn benchmark (n=400, three seeds; paper Section 8 performance boundaries)"),
    ("lnf/audit/verify_driver.py",     "parameterized oracle-suite driver"),
    ("lnf/audit/shrink_driver.py",     "replay/minimizer used by the regression corpus"),
    ("lnf/audit/model_boundary.py",    "minimized multi-source counterexample regression corpus, all PASS (paper Section 2.3)"),
    ("lnf/make_lnf_artifact_common.py","shared packaging machinery"),
    ("lnf/make_lnf_artifact_irred.py", "this script"),
] + RFG_ENUM

SCOPE_NOTE = (
    "The fast verification tiers rerun out of the box in minutes and must "
    "reproduce their counts digit-for-digit; the multi-hour exhaustive tiers "
    "and the frozen-sample real-CFG experiment (which needs the full "
    "six-binary corpus of the public repository -- the sample manifest "
    "`lnf/audit/samples/irred_realcfg_sample.tsv` pins its exact universe) "
    "are certified by the unedited transcripts in `lnf/audit/logs/` and are "
    "fully reproducible from a repository checkout. ")

EXTRA = """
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
"""

if __name__ == "__main__":
    build("dynlnf_irred_artifact.zip", "README_ARTIFACT_IRRED.md", MANIFEST,
          "Dynamic irreducible LNF",
          "Dynamic Maintenance of Loop Nesting Forests in Irreducible Flow Graphs",
          "lnf/run_irred_artifact.py", "irreducibleloopnestingforest", EXTRA,
          scope_note=SCOPE_NOTE)
