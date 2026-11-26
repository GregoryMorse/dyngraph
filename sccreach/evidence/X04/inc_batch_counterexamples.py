"""X04: counterexamples to the released do_inc_batch_reach_scc (ICAI2026 tag).

Run from anywhere:  python -I evidence/X04/inc_batch_counterexamples.py
Loads source/implementation/graph_ICAI2026.py as module `graph` and sccreach.py unchanged (cfg and dfs are not needed by
the functions used, they are stubbed). Builds the base graph by single insertions, adds the batch to succ/pred (as the
released test harness does), calls the released function and compares with the reachability of the new graph.
"""
import importlib.util
import itertools
import sys
import types
from pathlib import Path

SRC = Path(__file__).resolve().parents[2] / "source" / "implementation"
for name in ("cfg", "dfs"):
    sys.modules[name] = types.ModuleType(name)
spec = importlib.util.spec_from_file_location("graph", SRC / "graph_ICAI2026.py")
graph = importlib.util.module_from_spec(spec)
sys.modules["graph"] = graph
spec.loader.exec_module(graph)
spec2 = importlib.util.spec_from_file_location("sccreach", SRC / "sccreach.py")
S = importlib.util.module_from_spec(spec2)
spec2.loader.exec_module(S)


def truth(n, edges):
    succ = {v: set() for v in range(n)}
    for a, b in edges:
        succ[a].add(b)
    out = {}
    for x in range(n):
        seen, st = set(), [x]
        while st:
            v = st.pop()
            for w in succ[v]:
                if w not in seen:
                    seen.add(w)
                    st.append(w)
        out[x] = seen
    return out


def run(n, base, batch, full):
    succ = {v: set() for v in range(n)}
    pred = {v: set() for v in range(n)}
    djs, sccs, reach = S.init_reach_scc()
    for v in range(n):
        S.add_node_reach_scc(v, djs, sccs, reach)
    for a, b in base:
        succ[a].add(b)
        pred[b].add(a)
        S.do_inc_reach_scc(a, b, pred, djs, sccs, reach)
    for a, b in batch:
        succ[a].add(b)
        pred[b].add(a)
    S.do_inc_batch_reach_scc(list(batch), pred, succ, djs, sccs, reach, full)
    t = truth(n, list(base) + list(batch))
    find = [djs.find(v) for v in range(n)]
    comps = {r: sorted(sccs[r]) for r in sccs}
    rch = {r: sorted(reach[r]) for r in reach}
    want = {v: sorted(t[v]) for v in range(n)}
    scc_true = [sorted({u for u in range(n) if u == v or (u in t[v] and v in t[u])}) for v in range(n)]
    return find, comps, rch, want, scc_true


CASES = {
    "A (ancestor loses reach of merged component)": (5, [(0, 1), (0, 2), (0, 3), (4, 1)], [(1, 0), (2, 0)]),
    "B (cycle through two batch edges not merged)": (5, [(1, 3), (1, 4), (2, 0), (2, 4), (3, 0)], [(0, 2), (4, 1)]),
}
if __name__ == "__main__":
    for name, (n, base, batch) in CASES.items():
        for order in (batch, batch[::-1]):
            for full in (True, False):
                find, comps, rch, want, scc_true = run(n, base, order, full)
                print(name, "batch order", order, "fullrebuild", full)
                print("  find   ", find)
                print("  sccs   ", comps)
                print("  reach  ", rch)
                print("  truth reach by vertex", want)
                print("  truth scc by vertex  ", scc_true)
                bad = [v for v in range(n) if rch[find[v]] != want[v] or comps[find[v]] != scc_true[v]]
                print("  vertices with wrong state:", bad)
