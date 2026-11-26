# Dominator experiments and verification

The `dom_*.py` experiments, matching result JSONs, legacy benchmark/baseline
drivers and `lnf_probe_lazy_parking.py` now live together here.

- `tree_meet.py`, `bench_rebuild.py`, `tree_research/`: the SGL audit experiments
  previously under `dom/tools/`.
- `history/`: original source-preimage archives and preserved old caches.
- `relocation/`: the first relocation's unchanged receipts, evidence and dated
  migration scripts. Those dated scripts describe their original snapshot;
  they are not the current layout checker.

From the repository root:

```text
python dom/verify/dom_cached_failure.py --check-artifacts
python dom/verify/dom_family_query_gate_audit.py --random 100 --output <new-result.json>
python dom/verify/lnf_bench_dommethods.py --verify-baselines
python tools/organize_verification.py --verify
```

The Lean project remains in `../formal/`, raw CSVs in `../data/`, paper-table
generators in `../tools/`, and private manuscripts in ignored `dom_paper/`.
Neither general decremental headline is established by organizing these files.

Old JSON receipts, research logs and archived plans retain historical paths
and hashes. `dom_layout.py` and `dom_verification_layout.py` resolve recorded
moves and verify exact archived preimages plus current relocated bytes. They
do not excuse an arbitrary source change. Do not silently regenerate old JSONs
or treat a layout check as fresh Lean/proof verification.
