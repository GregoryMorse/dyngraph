"""Planning-time sanity check of literal Algorithms 1/2 (AMI 63, 88-106).

Not admissible evidence; the formal rounds re-derive everything.
"""
import itertools


def closure(V, E):
    reach = {v: set() for v in V}
    for v in V:
        stack = [w for (a, w) in E if a == v]
        while stack:
            w = stack.pop()
            if w not in reach[v]:
                reach[v].add(w)
                stack.extend(b for (a, b) in E if a == w)
    return reach


def offline(V, E):
    r = closure(V, E)
    root, scc = {}, {}
    for v in sorted(V):
        if v in root:
            continue
        comp = {v} | {w for w in r[v] if v in r[w]}
        for w in comp:
            root[w] = v
        scc[v] = comp
    reach = {c: set().union(*(r[w] for w in scc[c])) for c in scc}
    return root, scc, reach


class State:
    def __init__(self, V, E):
        self.V, self.E = set(V), set(E)
        self.root, self.scc, self.reach = offline(self.V, self.E)
        self.visits = 0

    def find(self, v):
        return self.root[v]

    def pred(self, w):
        return {a for (a, b) in self.E if b == w}

    def succ(self, w):
        return {b for (a, b) in self.E if a == w}

    def semantic(self):
        """Per-vertex reach: find-based query vs ground truth."""
        truth = closure(self.V, self.E)
        return {v: self.reach[self.find(v)] for v in self.V} == {
            v: set().union(*(truth[w] for w in self.V if self.find(w) == self.find(v)))
            for v in self.V}


def alg1_literal(st, x, y, pick):
    st.E.add((x, y))
    if x == y:
        if x in st.scc:
            st.reach[x] |= {y}
        return
    xc, yc = st.find(x), st.find(y)
    if xc == yc:
        return
    if xc in st.reach[yc]:
        C, R = set(st.scc[xc]), st.reach[xc] | {xc}
        for v in {st.find(z) for z in st.reach[yc] | {yc}}:
            if v != xc and xc in st.reach[v]:
                C |= st.scc[v]
                R |= st.reach[v] | {v}
                for w in st.scc[v]:
                    st.root[w] = xc
                del st.scc[v], st.reach[v]
        st.scc[xc], st.reach[xc], yc = C, R, xc
    P, Vis, R = [xc], set(), st.reach[yc] | {yc}
    while P:
        v = pick(P)
        P.remove(v)
        st.visits += 1
        st.reach[v] |= R
        Vis.add(v)
        for w in st.scc[v]:
            for z in st.pred(w):
                # literal: z (a vertex) tested against V (a set of roots)
                if z not in st.scc[v] and z not in Vis and st.find(z) not in P:
                    P.append(st.find(z))


def alg2_literal_minfix(st, x, y):
    """Literal Algorithm 2 except line 13 reads w in Q / subreach (else undefined)."""
    st.E.discard((x, y))
    if x == y:
        if x in st.scc and st.scc[x] == {x}:
            st.reach[x] -= {y}
        return
    xc, yc = st.find(x), st.find(y)
    if xc == yc:
        S = set(st.scc[xc])
        sub = [(a, b) for (a, b) in st.E if a in S and b in S]
        sroot, subscc, subreach = offline(S, sub)
        if len(subscc) == 1:
            return
        R = st.reach[xc] | {xc}
        for w in S:
            st.root[w] = w
        del st.scc[xc], st.reach[xc]
        Q, P = set(subscc), set()
        while Q:
            v = next(w for w in Q if not ((subreach[w] - {w}) & Q))
            st.scc[v] = subscc[v]
            for w in subscc[v]:
                st.root[w] = v
            ext = {st.find(z) for w in st.scc[v] for z in st.succ(w)}
            st.reach[v] = subreach[v] | set().union(
                *[st.reach[c] | {c} for c in ext if c not in S])
            S -= subscc[v]
            Q.discard(v)
    else:
        P, R = {xc}, st.reach[yc] | {yc}
    Vis = set()
    while P:
        v = next(w for w in P if not ((st.reach[w] - {w}) & P))
        U = set().union(*[st.reach[c] | {c} for w in st.scc[v]
                          for c in {st.find(z) for z in st.succ(w)} if c != v])
        st.reach[v] -= (R - U)
        P = (P - {v}) | {st.find(z) for w in st.scc[v] for z in st.pred(w)
                         if z not in st.scc[v] and z not in Vis}
        Vis.add(v)


if __name__ == "__main__":
    V = range(1, 11)
    E = {(1, 2), (1, 3), (1, 5), (2, 7), (3, 4), (4, 9), (4, 3), (4, 7),
         (5, 10), (5, 6), (6, 7), (7, 8), (7, 5), (7, 6)}
    st = State(V, E)
    print("fig2 roots/scc:", st.scc)
    print("fig2 reach:", {k: sorted(v) for k, v in st.reach.items()})
    alg1_literal(st, 5, 3, pick=lambda P: P[-1])
    print("after add (5,3) ok:", st.semantic(), st.scc)
    alg2_literal_minfix(st, 5, 3)
    print("after del (5,3) ok:", st.semantic())
    for v in sorted(st.V):
        if st.find(v) == v:
            print("  root", v, sorted(st.scc[v]), sorted(st.reach[v]))

    # Revisit growth of literal line 17 on a layered family of 2-cycles.
    for k in range(1, 9):
        Vs, Es = ["x", "y"], set()
        prev = ["x"]
        for i in range(k):
            layer = []
            for side in "AB":
                r, m = f"{side}{i}r", f"{side}{i}m"
                Vs += [r, m]
                Es |= {(r, m), (m, r)}
                Es |= {(m, p) for p in prev}  # non-root member points down
                layer.append(r)
            prev = layer
        st = State(Vs, Es)
        st.root = {v: (v[:-1] + "r" if v[-1] in "rm" and v not in "xy" else v) for v in Vs}
        st.scc = {}
        for v in Vs:
            st.scc.setdefault(st.root[v], set()).add(v)
        r = closure(Vs, Es)
        st.reach = {c: set().union(*(r[w] for w in st.scc[c])) for c in st.scc}
        alg1_literal(st, "x", "y", pick=lambda P: P[-1])
        print(f"k={k} vertices={len(Vs)} roots={len(st.scc)} visits={st.visits} ok={st.semantic()}")
