import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
a = "          for x in dfs_tree.succ[u]:\n            dfs_tree.remove_edge(u, x)\n"
assert a in src
b = "          _n0 = len(dfs_tree.succ[u])\n" + a + "          if len(dfs_tree.succ[u]) != 0: CNT[0] += 1\n          CNT[1] += _n0 >= 2\n"
m = types.ModuleType('m'); m.CNT=[0,0]; exec(compile(src.replace(a,b),'d','exec'), m.__dict__)
for seed in range(8000):
    rnd = random.Random(seed); n = rnd.randint(2,14)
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
    m.do_dec_remove_edge_dfs(S_,P,t,I,rev,x,y)
print("graph frames with >=2 kids:", m.CNT[1], " left with stale kids:", m.CNT[0])
