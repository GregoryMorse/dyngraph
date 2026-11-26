import sys, random, types, copy
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
m = types.ModuleType('m'); exec(compile(src,'d','exec'), m.__dict__)
def L(xs): return "[" + ", ".join(str(x) for x in xs) + "]"
cases=[]; seed=0
while len(cases) < int(sys.argv[1]):
    seed+=1
    rnd = random.Random(seed); n = rnd.randint(3,12)
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(1,3*n)): succ[rnd.randint(1,n)].add(rnd.randint(1,n))
    t,I,rev = m.do_dfs([], {v:set(s) for v,s in succ.items()})
    edges = [(x,y) for x in succ for y in succ[x] if t.pred.get(y)==x]
    if not edges: continue
    x,y = random.Random(seed*7+1).choice(edges)
    S_={v:set(s) for v,s in succ.items()}; P={v:set() for v in S_}
    for p in S_:
        for q in S_[p]: P[q].add(p)
    S_[x].remove(y); P[y].remove(x)
    vs = range(0,n+1)
    pred0 = [t.pred[v] if t.pred[v] is not None else 0 for v in vs]
    succ0 = [list(t.succ[v]) if v!=0 else [] for v in vs]
    rs0 = list(t.root_succ)
    pre0=[I[v][0] if v!=0 else I[0][0] for v in vs]; post0=[I[v][1] for v in vs]
    revl=[rev.get(i,0) for i in range(0, max(rev)+3)]
    gs=[list(S_[v]) if v!=0 else [] for v in vs]; gp=[list(P[v]) if v!=0 else [] for v in vs]
    m.do_dec_remove_edge_dfs(S_,P,t,I,rev,x,y)
    epre=[I[v][0] for v in vs]; epost=[I[v][1] for v in vs]
    epred=[t.pred[v] if t.pred[v] is not None else 0 for v in vs]
    cases.append((n,x,y,pred0,succ0,rs0,pre0,post0,revl,gs,gp,epre,epost,epred))
out=["import LNF.Reducible.DfsDeletionStack","open LNF.Reducible.DfsDel","def tbl (l : List (List Nat)) : Nat → List Nat := fun v => l.getD v []","def tn (l : List Nat) (d : Nat) : Nat → Nat := fun v => l.getD v d",
"def run1 (n x y : Nat) (pred0 : List Nat) (succ0 : List (List Nat)) (rs0 pre0 post0 rev0 : List Nat) (gs gp : List (List Nat)) : List Nat × List Nat × List Nat :=",
"  let c : Cfg Nat := { root := 0, gsucc := tbl gs, gpred := tbl gp, lab := fun v => v, x := x, y := y, bud := 3*n+5, wbud := 3*n+5 }",
"  let T : TreeS Nat := { pred := fun v => if v = 0 then none else some (tn pred0 0 v), succ := tbl succ0, rsucc := rs0 }",
"  let s : DS Nat := { tr := T, pre := tn pre0 0, post := tn post0 0, rev := tn rev0 0, vc := [], vis := [], ci0 := 0, ci1 := none, ts := 0, trig := none, r := none, done := [], lg := [] }",
"  match delInit c s with",
"  | none => ([], [], [])",
"  | some s1 =>",
"    let f := delRun c (2*n+5) (n+3) s1",
"    ((List.range (n+1)).map f.pre, (List.range (n+1)).map f.post, (List.range (n+1)).map (fun v => (f.tr.pred v).getD 0))"]
for i,(n,x,y,pred0,succ0,rs0,pre0,post0,revl,gs,gp,epre,epost,epred) in enumerate(cases):
    out.append(f"#eval (run1 {n} {x} {y} {L(pred0)} [{', '.join(L(a) for a in succ0)}] {L(rs0)} {L(pre0)} {L(post0)} {L(revl)} [{', '.join(L(a) for a in gs)}] [{', '.join(L(a) for a in gp)}] == ({L(epre)}, {L(epost)}, {L(epred)}) : Bool)")
open(sys.argv[2],'w',encoding='utf8').write("\n".join(out)+"\n")
