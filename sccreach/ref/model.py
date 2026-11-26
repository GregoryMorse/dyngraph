"""Independent Python reference model for the SCC + reachability paper (AMI 63, 88-106).

Contents
  * ground truth for reachability (paths of length >= 1) by two independent methods;
  * the maintained state (lp, scc, reach) with a union-find that has `unmerge`;
  * Algorithm 1 as printed ("literal": the visited test compares a vertex with the set V of roots);
  * Algorithm 2 as printed ("literal": line 13 chooses from the empty set P, which is reported as Stuck);
  * variants used to test the planned errata:
      Alg 1  "fixed"     the visited test is on roots (find(z) not in V);
      Alg 2  "min"       line 13 reads w in Q (with subreach); everything else as printed (E01, E02);
             "seednew"   after the rebuild loop P is seeded with the new sub-components (E03);
             "fixed"     line 13 over Q, P seeded with the external predecessors of the split SCC,
                         and the visited test on roots (E01-E04).

Nothing here is evidence for a Lean claim; it is the executable ground truth of rounds R03-R05.
Choices ("remove some v from P", "any of") are made by a `choose` function over the candidate list.
"""
import random
from collections import Counter


class Stuck(Exception):
    """Raised when a printed `any of {...}` has no candidate (the choice is from an empty set)."""

    def __init__(self, line, detail=""):
        super().__init__(f"line {line}: choice from an empty set {detail}".strip())
        self.line = line


# ---------------------------------------------------------------- choice strategies
def first(c):
    return c[0]


def last(c):
    return c[-1]


def smallest(c):
    return min(c, key=repr)


def largest(c):
    return max(c, key=repr)


def seeded(seed):
    rng = random.Random(seed)
    return lambda c: c[rng.randrange(len(c))]


STRATEGIES = {"fifo": first, "lifo": last, "min": smallest, "max": largest}


# ---------------------------------------------------------------- digraphs and ground truth
class Digraph:
    def __init__(self, vertices=(), edges=()):
        self.V = set(vertices)
        self.succ = {v: set() for v in self.V}
        self.pred = {v: set() for v in self.V}
        for (a, b) in edges:
            self.add_edge(a, b)

    def copy(self):
        return Digraph(self.V, self.edges())

    def edges(self):
        return {(a, b) for a in self.V for b in self.succ[a]}

    def add_edge(self, a, b):
        for v in (a, b):
            if v not in self.V:
                self.V.add(v)
                self.succ[v], self.pred[v] = set(), set()
        self.succ[a].add(b)
        self.pred[b].add(a)

    def remove_edge(self, a, b):
        self.succ[a].discard(b)
        self.pred[b].discard(a)

    def induced(self, S):
        S = set(S)
        return Digraph(S, {(a, b) for a in S for b in self.succ[a] if b in S})


def reach_dfs(g):
    """reach[x] = vertices reachable from x by a path of length >= 1 (per-vertex search)."""
    out = {}
    for x in g.V:
        seen, stack = set(), list(g.succ[x])
        while stack:
            w = stack.pop()
            if w not in seen:
                seen.add(w)
                stack.extend(g.succ[w])
        out[x] = seen
    return out


def reach_fw(g):
    """The same relation by Floyd-Warshall on bitmask rows (no search)."""
    order = sorted(g.V, key=repr)
    idx = {v: i for i, v in enumerate(order)}
    row = [0] * len(order)
    for a in order:
        for b in g.succ[a]:
            row[idx[a]] |= 1 << idx[b]
    for k in range(len(order)):
        for i in range(len(order)):
            if row[i] >> k & 1:
                row[i] |= row[k]
    return {v: {order[j] for j in range(len(order)) if row[idx[v]] >> j & 1} for v in order}


def truth(g):
    a, b = reach_dfs(g), reach_fw(g)
    assert a == b, "ground-truth methods disagree"
    return a


def true_sccs(g, r=None):
    """Partition of V into SCCs: x ~ y iff x == y or (x reaches y and y reaches x)."""
    r = r if r is not None else truth(g)
    comps = {}
    for v in g.V:
        comps.setdefault(frozenset({v} | {w for w in r[v] if v in r[w]}), None)
    return set(comps)


# ---------------------------------------------------------------- union-find with unmerge
class UnionFind:
    """find with path compression; union(a, b) links the root of b under the root of a
    ("rank specified by the order of arguments")."""

    def __init__(self, items=()):
        self.parent = {v: v for v in items}
        self.steps = 0

    def find(self, x):
        root = x
        while self.parent[root] != root:
            root = self.parent[root]
            self.steps += 1
        while self.parent[x] != root:
            self.parent[x], x = root, self.parent[x]
        return root

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.parent[rb] = ra

    def unmerge(self, S):
        for w in S:
            self.parent[w] = w


# ---------------------------------------------------------------- maintained state
class State:
    """lp, scc: root -> members, reach: root -> vertices reached (paths of length >= 1)."""

    def __init__(self, g, root_rule=min, nuutila_order="sinks-first"):
        self.g = g
        self.root_rule = root_rule
        self.nuutila_order = nuutila_order
        self.rebuild()

    def rebuild(self):
        r = truth(self.g)
        self.lp = UnionFind(self.g.V)
        self.scc, self.reach = {}, {}
        for comp in sorted(true_sccs(self.g, r), key=lambda c: repr(sorted(c, key=repr))):
            root = self.root_rule(comp)
            for w in comp:
                self.lp.parent[w] = root
            self.scc[root] = set(comp)
            self.reach[root] = set().union(*(r[w] for w in comp))

    def find(self, v):
        return self.lp.find(v)

    def clone(self):
        c = State.__new__(State)
        c.g, c.root_rule, c.nuutila_order = self.g.copy(), self.root_rule, self.nuutila_order
        c.lp = UnionFind()
        c.lp.parent = dict(self.lp.parent)
        c.scc = {k: set(v) for k, v in self.scc.items()}
        c.reach = {k: set(v) for k, v in self.reach.items()}
        return c

    def nuutila(self, S):
        """Oracle for nuutilaReachSCC(subGraph(S)): (subscc, subreach), roots chosen by root_rule,
        components emitted sinks first (the order of Nuutila's algorithm)."""
        sub = self.g.induced(S)
        r = truth(sub)
        comps = list(true_sccs(sub, r))
        info = {}
        for comp in comps:
            root = self.root_rule(comp)
            info[root] = (set(comp), set().union(*(r[w] for w in comp)))
        order = sorted(info, key=lambda v: (len(info[v][1] - info[v][0]) if self.nuutila_order == "sinks-first" else 0, repr(v)))
        subscc = {v: info[v][0] for v in order}
        subreach = {v: info[v][1] for v in order}
        return subscc, subreach

    def canonical(self):
        return frozenset((frozenset(self.scc[c]), frozenset(self.reach[c])) for c in self.scc)

    def problems(self):
        """Disagreements with the ground truth (empty list = the state is exactly right)."""
        errs = []
        r = truth(self.g)
        want = true_sccs(self.g, r)
        have = {frozenset(m) for m in self.scc.values()}
        if have != want:
            errs.append("scc partition differs")
        if set(self.scc) != set(self.reach):
            errs.append("scc and reach have different keys")
        for c, m in self.scc.items():
            if c not in m:
                errs.append(f"root {c} not in its component")
            if any(self.find(w) != c for w in m):
                errs.append(f"find disagrees with scc[{c}]")
            want_reach = set().union(*(r[w] for w in m))
            if self.reach.get(c) != want_reach:
                errs.append(f"reach[{c}] = {sorted(self.reach.get(c, []), key=repr)} want {sorted(want_reach, key=repr)}")
        return errs

    def reaches(self, x, y):
        """Query of Section 3: lp.find(y) in reach[lp.find(x)]."""
        return self.find(y) in self.reach[self.find(x)]


# ---------------------------------------------------------------- Algorithm 1
def add_edge(st, x, y, variant="literal", choose=first, stats=None):
    """AddEdgeReachSCC after the edge (x, y) has been added to the graph.
    variant: "literal" (as printed) or "fixed" (visited test on roots). stats: Counter of root visits."""
    stats = stats if stats is not None else Counter()
    g = st.g
    g.add_edge(x, y)
    if x == y:                                              # 1-3
        if x in st.scc:
            st.reach[x] |= {y}
        return
    xc, yc = st.find(x), st.find(y)                         # 4
    if xc == yc:                                            # 5
        return
    if xc in st.reach[yc]:                                  # 6
        C, R = set(st.scc[xc]), st.reach[xc] | {xc}         # 7
        for v in {st.find(z) for z in st.reach[yc] | {yc}}:  # 8
            if v != xc and xc in st.reach[v]:               # 9
                C |= st.scc[v]                              # 10
                R |= st.reach[v] | {v}
                st.lp.union(xc, v)                          # 11
                del st.scc[v]
                del st.reach[v]
        st.scc[xc], st.reach[xc], yc = C, R, xc             # 12
    P, V, R = [xc], set(), st.reach[yc] | {yc}              # 13
    while P:                                                # 14
        v = choose(list(P))                                 # 15
        P.remove(v)
        st.reach[v] |= R                                    # 16
        V.add(v)
        stats[v] += 1
        members = st.scc[v]
        if variant == "literal":                            # 17
            new = [st.find(z) for w in members for z in g.pred[w] if z not in members and z not in V]
        else:
            new = [r for r in (st.find(z) for w in members for z in g.pred[w]) if r != v and r not in V]
        for r in new:
            if r not in P:
                P.append(r)
    return stats


# ---------------------------------------------------------------- Algorithm 2
def remove_edge(st, x, y, variant="literal", choose=first, stats=None):
    """RemoveEdgeReachSCC after the edge (x, y) has been removed from the graph.
    variant: "literal" (raises Stuck at line 13 on every split), "min", "seednew" or "fixed"."""
    stats = stats if stats is not None else Counter()
    g = st.g
    g.remove_edge(x, y)
    if x == y:                                              # 1-3
        if x in st.scc and st.scc[x] == {x}:
            st.reach[x] = st.reach[x] - {y}
        return
    xc, yc = st.find(x), st.find(y)                         # 4
    P = []
    if xc == yc:                                            # 5
        S = set(st.scc[xc])                                 # 6
        subscc, subreach = st.nuutila(S)                    # 7
        if len(subscc) == 1:                                # 8
            return
        R = st.reach[xc] | {xc}                             # 9
        S0 = set(S)
        st.lp.unmerge(S)                                    # 10
        del st.scc[xc]
        del st.reach[xc]
        Q, P = list(subscc), []                             # 11
        while Q:                                            # 12
            qset = set(Q)
            if variant == "literal":                        # 13
                cands = [w for w in P if not ((st.reach[w] - {w}) & qset)]
            else:
                cands = [w for w in Q if not ((subreach[w] - {w}) & qset)]
            if not cands:
                raise Stuck(13, f"(P = {P!r}, Q = {Q!r})")
            v = choose(cands)
            st.scc[v] = set(subscc[v])                      # 14
            for w in subscc[v] - {v}:                       # 15
                st.lp.union(v, w)
            ext = {st.find(z) for w in st.scc[v] for z in g.succ[w]}
            st.reach[v] = set(subreach[v]).union(           # 16
                *[st.reach[c] | {c} for c in ext if c not in S])
            S -= subscc[v]                                  # 17
            Q.remove(v)
        if variant == "seednew":
            P = list(subscc)
        elif variant == "fixed":
            P = []
            for w in S0:
                for z in g.pred[w]:
                    if z not in S0 and st.find(z) not in P:
                        P.append(st.find(z))
    else:                                                   # 18
        P, R = [xc], st.reach[yc] | {yc}                    # 19
    V = set()                                               # 20
    while P:                                                # 21
        pset = set(P)
        cands = [w for w in P if not ((st.reach[w] - {w}) & pset)]  # 22
        if not cands:
            raise Stuck(22, f"(P = {P!r})")
        v = choose(cands)
        U = set()
        for w in st.scc[v]:
            for z in g.succ[w]:
                c = st.find(z)
                if c != v:
                    U |= st.reach[c] | {c}
        st.reach[v] = st.reach[v] - (R - U)                 # 23
        stats[v] += 1
        P.remove(v)                                         # 24
        members = st.scc[v]
        if variant == "fixed":
            new = [r for r in (st.find(z) for w in members for z in g.pred[w]) if r != v and r not in V]
        else:
            new = [st.find(z) for w in members for z in g.pred[w] if z not in members and z not in V]
        for r in new:
            if r not in P:
                P.append(r)
        V.add(v)                                            # 25
    return stats


# ---------------------------------------------------------------- the Appendix A instance
APPENDIX_A_EDGES = {(1, 2), (1, 3), (1, 5), (2, 7), (3, 4), (4, 9), (4, 3), (4, 7),
                    (5, 10), (5, 6), (6, 7), (7, 8), (7, 5), (7, 6)}


def appendix_a_graph():
    return Digraph(range(1, 11), APPENDIX_A_EDGES)
