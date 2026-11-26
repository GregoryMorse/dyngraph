"""Cost cross-check instances for R32: Python counts of ref/cost.py, to be matched by the Lean theorems in
formal/SccReach/Test/CostCheck.lean.   python -I sccreach/ref/crosscheck.py [out.json]"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cost as C  # noqa: E402
import model as M  # noqa: E402


def counts(c):
    return {k: c[k] for k in ("visits", "scan", "finds", "union", "diff", "closure")}


def main():
    out = {}
    for variant in ("literal", "fixed"):
        st = M.State(M.Digraph([0, 1], []))
        out[f"insert01_{variant}"] = counts(C.add_edge(st, 0, 1, variant))
    st = M.State(M.Digraph([0, 1], []))
    C.add_edge(st, 0, 1, "fixed")
    out["delete01_after_insert01"] = counts(C.remove_edge(st, 0, 1))
    print(json.dumps(out, indent=1))
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(out, indent=1))


main()
