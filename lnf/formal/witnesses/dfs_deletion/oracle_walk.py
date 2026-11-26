"""Oracle walk W for deleting a tree edge (x, y) in dfs.py (see lnf/formal/DFS_DELETION_PROOF.md, Section 3).

W = the old Euler tour with the old subtree C = T(y) cut out and re-inserted as blocks: walk(q) visits the
old P-kids of q with a(c) < c0, then q's C-group (C-successors of q in increasing old pre, each still
unvisited one starting a block = graph DFS over C in adjacency-list order), then the old P-kids with
a(c) > b(y).  ref_dfs is the equivalent canonical DFS of G' (old preorder at P-vertices, adjacency order at
C-vertices); both equal the output of do_dec_remove_edge_dfs (witness: oracle_walk_invariants.py).
"""
import sys
sys.setrecursionlimit(100000)
RHO = 0
class Walk:
    """Oracle walk W for deleting tree edge (x,y): old P-tour with C-blocks inserted at group points."""
    def __init__(self, succ, old, oldkids, C, x, y):
        self.old, self.C, self.x, self.y = old, C, x, y
        a = lambda v: old[v][0]
        self.c0, self.by = old[y][0], old[y][1]
        c0, by = self.c0, self.by
        visC = set(); ev = []; par = {RHO: None}; kids = {}
        def block(z, p):
            visC.add(z); ev.append((z,0)); par[z] = p; kids.setdefault(p,[]).append(z); kids.setdefault(z,[])
            for z2 in succ[z]:
                if z2 in C and z2 not in visC: block(z2, z)
            ev.append((z,1))
        def walk(q, p):
            ev.append((q,0)); kids.setdefault(q,[])
            if p is not None: par[q] = p; kids.setdefault(p,[]).append(q)
            ks = [c for c in sorted(oldkids.get(q,[]), key=a) if c != y]
            for c in ks:
                if a(c) < c0: walk(c, q)
            cs = C if q == RHO else [z for z in succ[q] if z in C]
            for z in sorted(cs, key=a):
                if z not in visC: block(z, q)
            for c in ks:
                if a(c) > by: walk(c, q)
            ev.append((q,1))
        walk(RHO, None)
        self.ev, self.par, self.kids = ev, par, kids
        self.I = {}
        for i,(v,k) in enumerate(ev): self.I.setdefault(v,[None,None])[k] = i+1
        self.at = {i+1: v for i,(v,k) in enumerate(ev)}
        self.roots = [z for z in C if par[z] not in C]          # block roots
        self.c1 = max(self.I[z][1] for z in C)
    def pre(self, v): return self.I[v][0]
    def post(self, v): return self.I[v][1]


def ref_dfs(succ, old, vc0):
    # DFS from virtual root 0; roots in old pre order; non-vc0: succ sorted by old pre; vc0: adjacency order
    verts = sorted(succ, key=lambda v: old[v][0])
    I = {0:[1,None]}; pred = {0:None}; kids = {0:[]}; t = [2]; vis = {0}
    def order(u):
        return list(succ[u]) if u in vc0 else sorted(succ[u], key=lambda v: old[v][0])
    def go(u):
        for v in order(u):
            if v not in vis:
                vis.add(v); pred[v] = u; kids.setdefault(u,[]).append(v); kids[v]=[]
                I[v] = [t[0], None]; t[0]+=1; go(v); I[v][1] = t[0]; t[0]+=1
    for v in verts:
        if v not in vis:
            vis.add(v); pred[v]=0; kids[0].append(v); kids[v]=[]
            I[v]=[t[0],None]; t[0]+=1; go(v); I[v][1]=t[0]; t[0]+=1
    I[0][1] = t[0]
    return I, pred
