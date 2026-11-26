# Dominators

All standalone dominator research now lives here, rather than in `lnf/`.
The 2026-11-11 relocation did not change mathematical claims or Lean sources.

## Two independent lines of work

- **SGL formalization and algorithm audit:** `PLAN.md`, `claims.json`,
  `ERRATA.md`, `PSEUDOCODE.md`, `formal/` and `verify/tree_research/`. These are the
  existing Dom Lean project and its supporting experiments.
- **General decremental linear-space research:** start with
  [DOM_CLOSURE_BRIEF.md](DOM_CLOSURE_BRIEF.md), then
  [DOM_RESEARCH_PLAN.md](DOM_RESEARCH_PLAN.md). Its chronology is
  [RESEARCH_LOG_dom.md](RESEARCH_LOG_dom.md). Neither general headline
  follows from the separate SGL formalization.
- **Verification/experiments:** [verify/README.md](verify/README.md), including `verify/lnf_bench_dommethods.py`,
  `lnf_bench_domrealcfg.py`, `lnf_dom_baselines.py`,
  `lnf_probe_lazy_parking.py`, and the `dom_*.py` experiments. Historical
  filenames stay intact to preserve recognizable imports and provenance.
- **Public raw measurements:** `data/dom_bench_results.csv` and
  `data/dom_realcfg_results.csv`.
- **Private manuscripts:** `../dom_paper/`, including the historical
  manuscript, technical notes, bibliography, paper tables, PDF/build files
  and `dissertation/appendix_patch.tex`. This directory is Git-ignored.

Shared root modules (`dominators.py`, `graph.py`, etc.) remain shared input.
LNF's fused `lnf_dom.py`, LNF-specific dominance lemmas, bridge modules,
workload generators and artifact helpers remain in `lnf/`; moving them would
break the LNF project rather than separate the research.

## Entry points from the repository root

```text
python dom/verify/dom_cached_failure.py --check-artifacts
python dom/verify/dom_family_query_gate_audit.py --random 100 --output <new-result.json>
python dom/verify/lnf_bench_dommethods.py --verify-baselines
python dom/tools/dom_results_tables.py
python dom/make_dom_artifact.py
python tools/organize_verification.py --verify
```

The table generator writes private TeX into `dom_paper/`; the builder still
packages only code/data. It does not rebuild an artifact during relocation.
Use explicit fresh output paths when rerunning experiments: old result JSONs
are historical receipts, not files to silently regenerate for a layout change.

## Relocation evidence and historical commands

[The original relocation record](verify/relocation/RELOCATION_20261111.json) enumerates the first move,
before/after hashes and protected source hashes. Changed Python preimages
are retained in `verify/history/relocation_20261111_sources.zip`; the ZIP contains
source code only, no manuscripts or caches. `verify/dom_layout.py` checks BOTH the
saved old bytes and the exact migrated bytes when replaying a frozen source
receipt. It is not a waiver for arbitrary source changes or a new Lean audit.

Existing result JSONs, archived plans, the chronological research log, paper
sources and verification receipts retain literal historical paths/hashes.
Their `lnf/...` commands refer to the old layout. For current use, change a
standalone dominator entry point to `dom/verify/...`, a paper path to `dom_paper/...`,
and either benchmark CSV path to `dom/data/...`. Do not rewrite old evidence
or infer current proof verification merely from the successful move.

Follow `AGENTS.md` and the guarded runner for any actual Lean verification.
The current organization map is `../tools/layout/organization_20261111.json`;
no source, result, archived cache or receipt was discarded in this second move.
