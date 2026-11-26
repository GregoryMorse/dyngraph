"""Cost instrumentation and adversarial families (round R05).

Instrumented copies of Algorithms 1 and 2 (the printed Algorithm 1, the corrected Algorithm 2 of the
model) count, in unit costs:
  visits      component visits of the propagation loops
  scan        adjacency entries read (pred/succ lists)
  finds       union-find find calls
  union       elements touched by set unions (A |= B costs |B|)
  diff        elements touched by set differences (A - B costs |A|)
  closure     elements touched by a set-union transitive closure of the split SCC (the cost of
              nuutilaReachSCC under the contract "returns subscc and subreach"; see COST_MODEL_DRAFT.md)
Every instrumented run is checked against the uninstrumented model (same final state).
Nothing here is Lean evidence.
"""
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model as M  # noqa: E402


def total(c):
    return sum(c[k] for k in ("scan", "finds", "union", "diff", "closure"))


def closure_cost(sub_g, st):
    """Elements touched when subreach is built bottom-up by set unions over the sub-DAG."""
    sub = M.truth(sub_g)
    comps = M.true_sccs(sub_g, sub)
    cid = {w: c for c in comps for w in c}
    cost = 0
    for c in comps:
        for w in c:
            for z in sub_g.succ[w]:
                if cid[z] != c:
                    cost += len(sub[z]) + 1
        cost += len(c)
    return cost


def add_edge(st, x, y, variant="literal", choose=M.first):
    c = Counter()
    g = st.g
    g.add_edge(x, y)
    if x == y:
        if x in st.scc:
            st.reach[x] |= {y}
            c["union"] += 1
        return c
    xc, yc = st.find(x), st.find(y)
    c["finds"] += 2
    if xc == yc:
        return c
    if xc in st.reach[yc]:
        C, R = set(st.scc[xc]), st.reach[xc] | {xc}
        c["union"] += len(R)
        cand = {st.find(z) for z in st.reach[yc] | {yc}}
        c["finds"] += len(st.reach[yc]) + 1
        for v in cand:
            if v != xc and xc in st.reach[v]:
                C |= st.scc[v]
                R |= st.reach[v] | {v}
                c["union"] += len(st.scc[v]) + len(st.reach[v]) + 1
                st.lp.union(xc, v)
                del st.scc[v]
                del st.reach[v]
        st.scc[xc], st.reach[xc], yc = C, R, xc
    P, V, R = [xc], set(), st.reach[yc] | {yc}
    c["union"] += len(R)
    while P:
        v = choose(list(P))
        P.remove(v)
        st.reach[v] |= R
        c["union"] += len(R)
        V.add(v)
        c["visits"] += 1
        members = st.scc[v]
        for w in members:
            for z in g.pred[w]:
                c["scan"] += 1
                if variant == "literal":
                    if z not in members and z not in V:
                        c["finds"] += 1
                        r = st.find(z)
                        if r not in P:
                            P.append(r)
                else:
                    c["finds"] += 1
                    r = st.find(z)
                    if r != v and r not in V and r not in P:
                        P.append(r)
    return c


def remove_edge(st, x, y, choose=M.first):
    """Corrected Algorithm 2 (the model's "fixed" variant), instrumented."""
    c = Counter()
    g = st.g
    g.remove_edge(x, y)
    if x == y:
        if x in st.scc and st.scc[x] == {x}:
            st.reach[x] = st.reach[x] - {y}
            c["diff"] += 1
        return c
    xc, yc = st.find(x), st.find(y)
    c["finds"] += 2
    P = []
    if xc == yc:
        S = set(st.scc[xc])
        subscc, subreach = st.nuutila(S)
        c["closure"] += closure_cost(g.induced(S), st)
        if len(subscc) == 1:
            return c
        R = st.reach[xc] | {xc}
        c["union"] += len(R)
        S0 = set(S)
        st.lp.unmerge(S)
        del st.scc[xc]
        del st.reach[xc]
        Q = list(subscc)
        while Q:
            qset = set(Q)
            cands = [w for w in Q if not ((subreach[w] - {w}) & qset)]
            v = choose(cands)
            st.scc[v] = set(subscc[v])
            for w in subscc[v] - {v}:
                st.lp.union(v, w)
            ext = set()
            for w in st.scc[v]:
                for z in g.succ[w]:
                    c["scan"] += 1
                    c["finds"] += 1
                    ext.add(st.find(z))
            st.reach[v] = set(subreach[v])
            c["union"] += len(subreach[v])
            for cc in ext:
                if cc not in S:
                    st.reach[v] |= st.reach[cc] | {cc}
                    c["union"] += len(st.reach[cc]) + 1
            S -= subscc[v]
            Q.remove(v)
        P = []
        for w in S0:
            for z in g.pred[w]:
                c["scan"] += 1
                if z not in S0:
                    c["finds"] += 1
                    r = st.find(z)
                    if r not in P:
                        P.append(r)
    else:
        P, R = [xc], st.reach[yc] | {yc}
        c["union"] += len(R)
    V = set()
    while P:
        pset = set(P)
        cands = [w for w in P if not ((st.reach[w] - {w}) & pset)]
        v = choose(cands)
        U = set()
        for w in st.scc[v]:
            for z in g.succ[w]:
                c["scan"] += 1
                c["finds"] += 1
                cc = st.find(z)
                if cc != v:
                    U |= st.reach[cc] | {cc}
                    c["union"] += len(st.reach[cc]) + 1
        c["diff"] += len(R) + len(st.reach[v])
        st.reach[v] = st.reach[v] - (R - U)
        c["visits"] += 1
        P.remove(v)
        members = st.scc[v]
        for w in members:
            for z in g.pred[w]:
                c["scan"] += 1
                c["finds"] += 1
                r = st.find(z)
                if r != v and r not in V and r not in P:
                    P.append(r)
        V.add(v)
    return c


# ------------------------------------------------------------------ families
def f1_layered(k):
    """F1 (E04): layers of two 2-cycles; insertion (x, y). Vertices 4k+2."""
    V, E, prev = ["x", "y"], set(), ["x"]
    for i in range(k):
        layer = []
        for side in "AB":
            r, m = f"{side}{i}r", f"{side}{i}m"
            V += [r, m]
            E |= {(r, m), (m, r)} | {(m, p) for p in prev}
            layer.append(r)
        prev = layer
    return M.Digraph(V, E), ("x", "y")


def f2_layered_deletion(k):
    """F2 (E05a): ancestors A_i -> x and A_i -> T_j for all i, j; T_j -> W_l for all j, l; x -> y.
    Deleting (x, y) makes every ancestor rebuild the union of k successor reach sets of size k+1.
    Vertices 3k+2 + ... (k ancestors, k T, k W, x, y); edges Theta(k^2)."""
    A = [f"A{i}" for i in range(k)]
    T = [f"T{j}" for j in range(k)]
    W = [f"W{l}" for l in range(k)]
    E = {(a, "x") for a in A} | {(a, t) for a in A for t in T} | {(t, w) for t in T for w in W} | {("x", "y")}
    return M.Digraph(A + T + W + ["x", "y"], E), ("x", "y")


def f3_hub_split(s):
    """F3 (E05b): hub h and a transitive tournament D on d_0..d_{s-1}; every d_i -> h, h -> d_0 and
    d_0 -> d_j for j>0 is part of D. Deleting (h, d_0) splits the SCC; the sub-DAG D needs a
    set-union closure of cost Theta(|S| * m_S)."""
    D = [f"d{i}" for i in range(s)]
    E = {(D[i], D[j]) for i in range(s) for j in range(i + 1, s)} | {(d, "h") for d in D} | {("h", D[0])}
    return M.Digraph(D + ["h"], E), ("h", D[0])


def f4_halves(n):
    """F4 (COR-19): n/2 vertices reach u, v reaches n/2 vertices; insert (u, v)."""
    h = n // 2
    L = [f"l{i}" for i in range(h)]
    Rr = [f"r{i}" for i in range(h)]
    E = {(a, "u") for a in L} | {("v", b) for b in Rr}
    return M.Digraph(L + Rr + ["u", "v"], E), ("u", "v")


def reach_storage(st):
    return sum(len(r) for r in st.reach.values())


def f6_storage(n, loops):
    """F6 (E16): total reach storage of the transitive tournament with and without self-loops."""
    E = {(i, j) for i in range(n) for j in range(i + 1, n)}
    if loops:
        E |= {(i, i) for i in range(n)}
    return reach_storage(M.State(M.Digraph(range(n), E)))


def max_storage_exhaustive(n):
    best, arg = -1, None
    slots = [(a, b) for a in range(n) for b in range(n)]
    for mask in range(1 << len(slots)):
        es = [slots[i] for i in range(len(slots)) if mask >> i & 1]
        s = reach_storage(M.State(M.Digraph(range(n), es)))
        if s > best:
            best, arg = s, es
    return best, arg


def run(family, size, rule=lambda comp: min(comp, key=lambda v: (not str(v).endswith("r"), str(v))), choose=M.last):
    g, (x, y) = family(size)
    st = M.State(g, rule)
    ref = M.State(g.copy(), rule)
    if family is f1_layered:
        c = add_edge(st, x, y, "literal", choose)
        M.add_edge(ref, x, y, "literal", choose)
    elif family is f4_halves:
        c = add_edge(st, x, y, "fixed", choose)
        M.add_edge(ref, x, y, "fixed", choose)
    else:
        c = remove_edge(st, x, y, choose)
        M.remove_edge(ref, x, y, "fixed", choose)
    assert st.canonical() == ref.canonical() and not st.problems(), (family.__name__, size)
    c["n"], c["m"] = len(g.V), len(g.edges())
    return c, st
