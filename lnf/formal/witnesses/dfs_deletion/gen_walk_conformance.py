"""Emit Lean #eval checks that the Lean oracle walk (LNF/Reducible/DfsDeletionWalk.lean), the Lean deletion
model (delInit/delRun) and the python program agree on concrete instances.

Usage: python gen_walk_conformance.py CASES OUT.lean
Each check is `true` iff (a) the walk's event list equals the python oracle walk's, and (b) the walk's
stamps, the Lean model's final stamps and parents, and python's final dfs_int and parents all coincide.
"""
import sys, random, os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, REPO); sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import dfs as D
from oracle_walk import Walk, RHO


def L(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def LL(xss):
    return "[" + ", ".join(L(x) for x in xss) + "]"


def B(b):
    return "true" if b else "false"


cases = []; seed = 0
target = int(sys.argv[1])
while len(cases) < target:
    seed += 1
    rnd = random.Random(seed); n = rnd.randint(3, 10)
    succ = {v: [] for v in range(1, n + 1)}
    for _ in range(rnd.randint(1, 3 * n)):
        a, b = rnd.randint(1, n), rnd.randint(1, n)
        if b not in succ[a]:
            succ[a].append(b)
    t, I, rev = D.do_dfs([], {v: list(s) for v, s in succ.items()})
    # a few random insertions first, so the old state is not always a fresh static DFS
    for _ in range(rnd.randint(0, 3)):
        a, b = rnd.randint(1, n), rnd.randint(1, n)
        if b not in succ[a]:
            succ[a].append(b); D.do_inc_add_edge_dfs(succ, t, I, rev, a, b)
    edges = [(x, y) for x in succ for y in succ[x] if t.pred.get(y) == x]
    if not edges:
        continue
    x, y = rnd.choice(edges)
    pred = {v: set() for v in succ}
    for p in succ:
        for q in succ[p]:
            pred[q].add(p)
    vs = range(0, n + 1)
    old = {k: list(v) for k, v in I.items()}
    oldkids = {u: list(t.succ[u]) for u in t.succ if u != RHO}; oldkids[RHO] = list(t.root_succ)
    C = t.subTree(y)
    pred0 = [t.pred[v] if t.pred[v] is not None else 0 for v in vs]
    succ0 = [list(t.succ[v]) if v != 0 else [] for v in vs]
    rs0 = list(t.root_succ)
    pre0 = [I[v][0] for v in vs]; post0 = [I[v][1] for v in vs]
    revl = [rev.get(i, 0) for i in range(0, max(rev) + 3)]
    succ[x].remove(y); pred[y].remove(x)
    gs = [list(succ[v]) if v != 0 else [] for v in vs]
    gp = [sorted(pred[v]) if v != 0 else [] for v in vs]
    cl = sorted(C, key=lambda v: old[v][0])
    W = Walk(succ, old, oldkids, C, x, y)
    wev = [(v, k == 1) for (v, k) in W.ev]
    D.do_dec_remove_edge_dfs(succ, pred, t, I, rev, x, y)
    epre = [I[v][0] for v in vs]; epost = [I[v][1] for v in vs]
    epred = [t.pred[v] if t.pred[v] is not None else 0 for v in vs]
    assert W.I == I
    cases.append((n, x, y, pred0, succ0, rs0, pre0, post0, revl, gs, gp, cl, wev, epre, epost, epred))

out = ["import LNF.Reducible.DfsDeletionWalk",
       "open LNF.Reducible.DfsDel",
       "def tbl (l : List (List Nat)) : Nat → List Nat := fun v => l.getD v []",
       "def tn (l : List Nat) (d : Nat) : Nat → Nat := fun v => l.getD v d",
       "def chk (n x y : Nat) (pred0 : List Nat) (succ0 : List (List Nat)) (rs0 pre0 post0 rev0 : List Nat)",
       "    (gs gp : List (List Nat)) (cl : List Nat) (wev : List (Nat × Bool)) (epre epost epred : List Nat) : Bool :=",
       "  let c : Cfg Nat := { root := 0, gsucc := tbl gs, gpred := tbl gp, lab := fun v => v, x := x, y := y,",
       "                       bud := 3*n+5, wbud := 3*n+5 }",
       "  let T : TreeS Nat := { pred := fun v => if v = 0 then none else some (tn pred0 0 v), succ := tbl succ0, rsucc := rs0 }",
       "  let I : WIn Nat := { T0 := T, a := tn pre0 0, b := tn post0 0, cl := cl }",
       "  let ev := walkEv c I (n+2) (n+2)",
       "  let wpre := (List.range (n+1)).map (fun v => wTime c I (n+2) (n+2) (v, false))",
       "  let wpost := (List.range (n+1)).map (fun v => wTime c I (n+2) (n+2) (v, true))",
       "  let s : DS Nat := { tr := T, pre := tn pre0 0, post := tn post0 0, rev := tn rev0 0, vc := [], vis := [],",
       "                      ci0 := 0, ci1 := none, ts := 0, trig := none, r := none, done := [], lg := [] }",
       "  match delInit c s with",
       "  | none => false",
       "  | some s1 =>",
       "    let f := delRun c (2*n+5) (n+3) s1",
       "    let mpre := (List.range (n+1)).map f.pre",
       "    let mpost := (List.range (n+1)).map f.post",
       "    let mpred := (List.range (n+1)).map (fun v => (f.tr.pred v).getD 0)",
       "    ev == wev && wpre == epre && wpost == epost && mpre == epre && mpost == epost && mpred == epred"]
for (n, x, y, pred0, succ0, rs0, pre0, post0, revl, gs, gp, cl, wev, epre, epost, epred) in cases:
    W_ = "[" + ", ".join(f"({v}, {B(k)})" for v, k in wev) + "]"
    out.append(f"#eval chk {n} {x} {y} {L(pred0)} {LL(succ0)} {L(rs0)} {L(pre0)} {L(post0)} {L(revl)} "
               f"{LL(gs)} {LL(gp)} {L(cl)} {W_} {L(epre)} {L(epost)} {L(epred)}")
open(sys.argv[2], 'w', encoding='utf8').write("\n".join(out) + "\n")
print(len(cases), 'cases written')
