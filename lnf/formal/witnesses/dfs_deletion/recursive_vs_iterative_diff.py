import sys, random, copy, types
sys.path.insert(0, 'D:/Source/Repos/dyngraph')
import graph
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
old = "while len(vc) != 0: ts, trigger, r = delHybridDFS(r, ts, trigger, r)"
assert old in src
new = "while len(vc) != 0: ts, trigger, r = delHybridDFSRecursive(r, ts, trigger, r)"
def mk(s):
    m = types.ModuleType('m'); m.__dict__['__name__']='m'; exec(compile(s,'dfs','exec'), m.__dict__); return m
D_it = mk(src); D_rc = mk(src.replace(old, new))
def valid(succ, tree, I, rev, n):
    ps = sorted(I[v][0] for v in I) + sorted(I[v][1] for v in I)
    if sorted(ps) != list(range(min(ps), min(ps)+len(ps))): return "nondense"
    for v in I:
        if I[v][0] >= I[v][1]: return "badint"
    for v in I:
        if v==0: continue
        p = tree.pred[v]
        if p is None or p not in I: return "nopar"
        if p!=0 and v not in succ[p]: return "tree-not-edge"
        if not (I[p][0] < I[v][0] and I[v][1] < I[p][1]): return "notnested"
    for x in succ:
        for y in succ[x]:
            if I[x][1] < I[y][0]: return "fwdcross"
    return None
def run(seed):
    rnd = random.Random(seed)
    n = rnd.randint(2, 14)
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(1, 3*n)):
        a,b = rnd.randint(1,n), rnd.randint(1,n)
        succ[a].add(b)
    out = []
    for D in (D_it, D_rc):
        S = {v:set(s) for v,s in succ.items()}
        S[0] = set()
        t, I, rev = D.do_dfs([], {v:s for v,s in S.items() if v!=0} | {0:set()}) if False else D.do_dfs([], {v:set(s) for v,s in succ.items()})
        out.append((S,t,I,rev))
    return succ, out
bad = {'it':0,'rc':0,'diff':0,'exc':0}; tot=0; ex=[]
for seed in range(int(sys.argv[1])):
    succ, base = run(seed)
    tree0 = base[0][1]
    edges = [(x,y) for x in succ for y in succ[x] if tree0.pred.get(y)==x]
    if not edges: continue
    rnd = random.Random(seed*7+1); x,y = rnd.choice(edges)
    res = []
    for k,D in enumerate((D_it, D_rc)):
        S = {v:set(s) for v,s in succ.items()}
        P = {v:set() for v in S}
        for a in S:
            for b in S[a]: P[b].add(a)
        t, I, rev = D.do_dfs([], {v:set(s) for v,s in succ.items()})
        S[x].remove(y); P[y].remove(x)
        try:
            D.do_dec_remove_edge_dfs(S, P, t, I, rev, x, y)
            res.append((valid(S,t,I,rev,len(S)), {v:list(I[v]) for v in I}, dict(t.pred)))
        except Exception as e:
            res.append(("EXC "+repr(e)[:60], None, None))
    tot+=1
    if res[0][0] is not None: bad['it']+=1
    if res[1][0] is not None: bad['rc']+=1
    if res[0][1]!=res[1][1] or res[0][2]!=res[1][2]: bad['diff']+=1
    if (res[0][0] or res[1][0] or res[0][1]!=res[1][1]) and len(ex)<4: ex.append((seed,x,y,res[0][0],res[1][0]))
print(tot, bad, ex)

# staleness probe
stale = 0; tot2 = 0
for seed in range(6000):
    succ, base = run(seed)
    tree0 = base[0][1]
    edges = [(x,y) for x in succ for y in succ[x] if tree0.pred.get(y)==x]
    if not edges: continue
    rnd = random.Random(seed*7+1); x,y = rnd.choice(edges)
    D = D_it
    S_ = {v:set(s) for v,s in succ.items()}
    P = {v:set() for v in S_}
    for a in S_:
        for b in S_[a]: P[b].add(a)
    t, I, rev = D.do_dfs([], {v:set(s) for v,s in succ.items()})
    S_[x].remove(y); P[y].remove(x)
    D.do_dec_remove_edge_dfs(S_, P, t, I, rev, x, y)
    tot2 += 1
    for u in t.succ:
        if u == t.virtual_root: continue
        for c in t.succ[u]:
            if t.pred[c] != u: stale += 1; break
    if any(t.pred[c]!=0 for c in t.succ[0] if False): pass
print("stale-in-succ cases", stale, "of", tot2)
