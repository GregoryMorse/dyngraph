"""E29: the released nuutila_reach_scc re-sorts and re-tests the merge set after every pop of the component stack.
Compare the released text (source/implementation/sccreach.py, the ICAI2026 tag) with the fixed text (../sccreach.py, the loop
dedented out of the `while`): identical (sccs, reach) on many graphs, and the number of tests `x not in reach[v]`
and the total sorted length on a hub family.  Run: python -I sccreach/evidence/X18/fix_check.py"""
import ast, itertools, random, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

def load(path, instrument):
    src = Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "nuutila_reach_scc")
    class T(ast.NodeTransformer):
        def visit_For(self, node):
            self.generic_visit(node)
            if isinstance(node.iter, ast.Call) and getattr(node.iter.func, "id", "") == "sorted":
                node.body.insert(0, ast.parse("C[0] += 1").body[0])
                return [ast.parse("C[1] += len(l)").body[0], node]
            return node
    if instrument:
        fn = ast.fix_missing_locations(T().visit(fn))
    code = ast.unparse(fn)
    ns = {"C": [0, 0]}
    exec(code, ns)
    return ns["nuutila_reach_scc"], ns["C"]

rel, crel = load(ROOT / "source/implementation/sccreach.py", True)
fix, cfix = load(ROOT.parent / "sccreach.py", True)

def run(f, n, adj, S):
    succ = {v: list(adj[v]) for v in range(n)}
    a, b = f(succ, None if S is None else set(S))
    return {k: sorted(v) for k, v in a.items()}, {k: sorted(v) for k, v in b.items()}

cnt = 0
for n in (1, 2, 3):
    pairs = [(u, w) for u in range(n) for w in range(n)]
    for mask in range(1 << len(pairs)):
        adj = [[w for (u, w) in pairs if u == v and (mask >> pairs.index((u, w))) & 1] for v in range(n)]
        subs = [None] + [list(c) for k in range(n + 1) for c in itertools.combinations(range(n), k)]
        for S in subs:
            assert run(rel, n, adj, S) == run(fix, n, adj, S), (n, adj, S); cnt += 1
rng = random.Random(1)
for n in range(4, 11):
    for _ in range(3000 if n < 8 else 800):
        p = rng.choice([0.1, 0.2, 0.35, 0.6])
        adj = [[w for w in range(n) if rng.random() < p] for v in range(n)]
        for v in range(n): rng.shuffle(adj[v])
        S = None if rng.random() < 0.4 else [v for v in range(n) if rng.random() < 0.7]
        assert run(rel, n, adj, S) == run(fix, n, adj, S), (n, adj, S); cnt += 1
print("identical (sccs, reach) on", cnt, "graph/subgraph instances")

# hub family: vertex 0 has an edge to each of r sinks 1..r (the hub is a trivial component with r distinct successor components)
print("r  tests(rel) tests(fix) sorted-len(rel) sorted-len(fix)")
for r in (10, 20, 40, 80, 160, 320):
    n = r + 1
    adj = [list(range(1, n))] + [[] for _ in range(r)]
    for f, c in ((rel, crel), (fix, cfix)): c[0] = c[1] = 0
    run(rel, n, adj, None); run(fix, n, adj, None)
    print(r, crel[0], cfix[0], crel[1], cfix[1])
