"""Package the review artifact for the REDUCIBLE manuscript.

Usage:  python lnf/make_lnf_artifact_red.py
Output: artifacts/dynlnf_red_artifact.zip, plus
        lnf/README_ARTIFACT_RED.md (regenerated on every run).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from make_lnf_artifact_common import ROOT_MODULES, LNF_CORE, RFG_ENUM, build

MANIFEST = ROOT_MODULES + LNF_CORE + [
    ("lnf/lnf_views.py",               "import dependency of the lnf_all facade"),
    ("lnf/lnf_all.py",                 "facade module (used by the model-boundary driver)"),
    ("lnf/run_red_artifact.py",        "one-command reproduction of every paper number"),
    ("lnf/lnf_bench.py",               "benchmark helpers (quadratic family driver)"),
    ("lnf/audit/bench_red_local.py",   "local-edit benchmark: dynamic vs recompute (paper Table 2)"),
    ("lnf/audit/bench_red_realcfg.py", "real-CFG replay + toggles, probe-rejecting driver (paper Table 3)"),
    ("lnf/audit/shrink_driver.py",     "replay/minimizer used by the regression corpus"),
    ("lnf/audit/model_boundary.py",    "minimized multi-source counterexample regression corpus, all PASS (paper Section 2)"),
    ("lnf/audit/exhaustive_small.py",  "exhaustive suite: EVERY labeled digraph incl. multi-source, n<=4, both pipelines"),
    ("graph_enum.py",                  "isomorph-free CFG enumeration entry point (shim over the rfg_enum package below): exact counts, T1/T2 axis, election reducibility, OEIS programs"),
    ("lnf/audit/exhaustive_noniso.py", "exhaustive suite: every CFG isomorphism class to n=5, both pipelines, T1/T2 reducibility axis"),
    ("lnf/audit/exhaustive_labeled_red.py", "exhaustive suite: every labeled reducible single-source digraph, n<=6 (S(6)=2,274,106 graphs), both pipelines"),
    ("lnf/make_lnf_artifact_common.py","shared packaging machinery"),
    ("lnf/make_lnf_artifact_red.py",   "this script"),
    ("lnf/audit/logs/README_red.md",
     "per-transcript provenance: command, code state, platform, final counts",
     "lnf/audit/logs/README.md"),
    ("lnf/audit/logs/bench_red_local.log",
     "certified transcript behind paper Table 2 (local-edit benchmark sweep)"),
    ("lnf/audit/logs/bench_red_realcfg.log",
     "certified transcript behind paper Table 3 (full 200-CFG corpus replay + toggles)"),
    ("lnf/audit/logs/run_red_artifact_big.log",
     "certified transcript of the full --big runner: Table 1 suites, "
     "n=5 CFG-class (4,057,656 replays) and n=6 labeled (9,096,316 replays) "
     "exhaustive tiers, zero failures"),
] + RFG_ENUM

SCOPE_NOTE = (
    "The fast verification tiers rerun out of the box in minutes and must "
    "reproduce their counts digit-for-digit; the multi-hour exhaustive tiers, "
    "the benchmark tables, and the full real-CFG corpus are certified by the "
    "unedited transcripts in `lnf/audit/logs/` (provenance in "
    "`lnf/audit/logs/README.md`) and are fully reproducible from a checkout "
    "of the public repository. ")

EXTRA = """
Individual steps (all invoked by the runner):

    python lnf/audit/model_boundary.py      # multi-source regression corpus (all PASS)
    python lnf/audit/exhaustive_small.py    # exhaustive n<=4: every labeled digraph, both pipelines
    python lnf/audit/exhaustive_noniso.py   # exhaustive CFG classes to n=5 (--simple for the fast variant)
    python lnf/audit/exhaustive_labeled_red.py 5   # labeled reducible single-source suite (6 for the full n=6 run, hours)
    python lnf/audit/bench_red_local.py     # local-edit table
    python lnf/audit/bench_red_realcfg.py   # real-CFG table (needs cfgs/)
"""

if __name__ == "__main__":
    build("dynlnf_red_artifact.zip", "README_ARTIFACT_RED.md", MANIFEST,
          "Dynamic reducible LNF",
          "Fully Dynamic Maintenance of Loop Nesting Forests in Reducible Flow Graphs",
          "lnf/run_red_artifact.py", "reducibleloopnestingforest", EXTRA,
          scope_note=SCOPE_NOTE)
