import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
m = types.ModuleType('m'); exec(compile(src,'d','exec'), m.__dict__)
def valid(succ, tree, I, rev, n):
    ps = sorted([I[v][0] for v in I] + [I[v][1] for v in I])
    if ps != list(range(ps[0], ps[0]+len(ps))): return "nondense"
    for v in I:
        if I[v][0] >= I[v][1]: return "badint"
    for v in I:
        if v==0: continue
        p = tree.pred[v]
        if p is None: return "nopar"
        if p!=0 and v not in succ[p]: return "tree-not-edge"
        if not (I[p][0] < I[v][0] and I[v][1] < I[p][1]): return "notnested"
        if v not in tree.succ[p]: return "notinsucc"
        if p==0 and v not in tree.root_succ: return "notinrootsucc"
    for u in tree.succ:
        for c in tree.succ[u]:
            if u!=0 and tree.pred[c]!=u: return "stale"
    for x in succ:
        for y in succ[x]:
            if I[x][1] < I[y][0]: return "fwdcross"
    for t,v in rev.items():
        if I[v][0]!=t and I[v][1]!=t: return "badrev"
    # child order = pre order
    for u in tree.succ:
        ks = tree.root_succ if u==0 else tree.succ[u]
        pr=[I[c][0] for c in ks]
        if pr!=sorted(pr): return "childorder"
    return None
bad={}; ops=0; first=[]
N=int(sys.argv[1]); maxn=int(sys.argv[2])
for seed in range(N):
    rnd = random.Random(seed); n = rnd.randint(3,maxn)
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(0,2*n)): succ[rnd.randint(1,n)].add(rnd.randint(1,n))
    t,I,rev = m.do_dfs([], {v:set(s) for v,s in succ.items()})
    pred = {v:set() for v in succ}
    for a in succ:
        for b in succ[a]: pred[b].add(a)
    for step in range(25):
        if rnd.random()<0.5:
            es=[(a,b) for a in succ for b in succ[a]]
            if not es: continue
            x,y = rnd.choice(es)
            succ[x].remove(y); pred[y].remove(x)
            op=('del',x,y)
            try: m.do_dec_remove_edge_dfs(succ,pred,t,I,rev,x,y)
            except Exception as e: bad['exc']=bad.get('exc',0)+1; first.append((seed,step,op,repr(e)[:50])); break
        else:
            x,y = rnd.randint(1,n), rnd.randint(1,n)
            if y in succ[x]: continue
            succ[x].add(y); pred[y].add(x)
            op=('ins',x,y)
            try: m.do_inc_add_edge_dfs(succ,t,I,rev,x,y)
            except Exception as e: bad['exc']=bad.get('exc',0)+1; first.append((seed,step,op,repr(e)[:50])); break
        ops+=1
        r=valid(succ,t,I,rev,n)
        if r: bad[r]=bad.get(r,0)+1; first.append((seed,step,op,r)); break
print(ops, bad, first[:6])
