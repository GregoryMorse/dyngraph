"""X19: differential test of the repaired do_inc_batch_reach_scc (repository sccreach.py) against the reachability of the new graph.

Run:  python -I evidence/X19/inc_batch_fix_check.py
Builds the base graph by single insertions, adds the batch to succ/pred, calls the function (both fullrebuild values) and compares
find / sccs / reach with the truth. The released (tag) function is run on the same instances for the failure count.
"""
import importlib.util, itertools, random, sys, types
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for name in ("cfg", "dfs"):
    sys.modules[name] = types.ModuleType(name)
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); sys.modules[name] = m; spec.loader.exec_module(m); return m
graph = load("graph", ROOT / "source/implementation/graph_ICAI2026.py")
FIX = load("sccreach_fix", ROOT.parent / "sccreach.py")
REL = load("sccreach_rel", ROOT / "source/implementation/sccreach.py")

def truth(n, edges):
    succ = {v: set() for v in range(n)}
    for a, b in edges: succ[a].add(b)
    out = {}
    for x in range(n):
        seen, st = set(), [x]
        while st:
            v = st.pop()
            for w in succ[v]:
                if w not in seen: seen.add(w); st.append(w)
        out[x] = seen
    return out

def run(S, n, base, batch, full):
    succ = {v: set() for v in range(n)}; pred = {v: set() for v in range(n)}
    djs, sccs, reach = S.init_reach_scc()
    for v in range(n): S.add_node_reach_scc(v, djs, sccs, reach)
    for a, b in base:
        succ[a].add(b); pred[b].add(a); S.do_inc_reach_scc(a, b, pred, djs, sccs, reach)
    for a, b in batch:
        succ[a].add(b); pred[b].add(a)
    S.do_inc_batch_reach_scc(list(batch), pred, succ, djs, sccs, reach, full)
    t = truth(n, list(base) + list(batch))
    scc = {v: frozenset({u for u in range(n) if u == v or (u in t[v] and v in t[u])}) for v in range(n)}
    ok = True
    roots = {djs.find(v) for v in range(n)}
    ok &= set(sccs) == roots and set(reach) == roots
    for v in range(n):
        r = djs.find(v)
        ok &= frozenset(sccs[r]) == scc[v] and r in scc[v] and reach[r] == t[v]
        ok &= all(djs.find(u) == r for u in scc[v])
    return bool(ok)

def check(n, base, batch):
    res = {}
    for full in (True, False):
        for tag, S in (("fix", FIX), ("rel", REL)):
            try: res[(tag, full)] = run(S, n, base, batch, full)
            except Exception: res[(tag, full)] = False
    return res

if __name__ == "__main__":
    tot = {("fix", True): 0, ("fix", False): 0, ("rel", True): 0, ("rel", False): 0}
    cnt = 0
    def add(n, base, batch):
        global cnt
        cnt += 1
        for k, v in check(n, base, batch).items():
            if not v: tot[k] += 1
            if not v and k[0] == "fix": print("FIX FAILS", n, base, batch, k)
    # exhaustive n = 3: every base (with loops), every batch of 2-4 pairs in every order
    n = 3
    pairs = [(a, b) for a in range(n) for b in range(n)]
    for mask in range(1 << len(pairs)):
        base = [p for i, p in enumerate(pairs) if mask >> i & 1]
        for k in (2, 3):
            for batch in itertools.combinations(pairs, k):
                add(n, base, batch)
    print("exhaustive n=3:", cnt, tot)
    rnd = random.Random(1)
    for n, trials in ((4, 20000), (5, 20000), (6, 10000), (8, 6000)):
        pairs = [(a, b) for a in range(n) for b in range(n)]
        for _ in range(trials):
            base = [p for p in pairs if rnd.random() < rnd.choice([0.08, 0.15, 0.3])]
            rnd.shuffle(base)
            batch = rnd.sample(pairs, rnd.randint(2, min(6, len(pairs))))
            add(n, base, batch)
    print("total instances", cnt, "failures:", {f"{k[0]}/full={k[1]}": v for k, v in tot.items()})
