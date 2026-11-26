import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
a="          for x in dfs_tree.succ[u]: dfs_tree.remove_edge(u, x)\n          f[\"children\"]"
assert a in src
fixed = src.replace(a, "          for x in list(dfs_tree.succ[u]): dfs_tree.remove_edge(u, x)\n          f[\"children\"]")
def mk(s):
    m = types.ModuleType('m'); exec(compile(s,'d','exec'), m.__dict__); return m
A=mk(src); B=mk(fixed)
diff=0; tot=0; stale=0; invalid=0
for seed in range(int(sys.argv[1])):
    rnd = random.Random(seed); n = rnd.randint(3,int(sys.argv[2]))
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(1,2*n)): succ[rnd.randint(1,n)].add(rnd.randint(1,n))
    res=[]
    for M in (A,B):
        S={v:set(s) for v,s in succ.items()}
        t,I,rev = M.do_dfs([], {v:set(s) for v,s in S.items()})
        x,y = random.Random(seed).randint(1,n), random.Random(seed+1).randint(1,n)
        if y in S[x] or not (I[x][1] < I[y][0]): res.append(None); continue
        S[x].add(y)
        M.do_inc_add_edge_dfs(S,t,I,rev,x,y)
        st = any(t.pred[c]!=u for u in t.succ if u!=0 for c in t.succ[u])
        res.append(({v:tuple(I[v]) for v in I}, dict(t.pred), st))
    if res[0] is None: continue
    tot+=1
    if res[0][:2]!=res[1][:2]: diff+=1
    if res[0][2]: stale+=1
print(tot,"differ:",diff,"stale-at-end(actual):",stale)
