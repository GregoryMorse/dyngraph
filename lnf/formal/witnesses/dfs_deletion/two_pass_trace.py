import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
def rep(a,b):
    global src
    assert a in src, a
    src = src.replace(a,b)
rep("def do_dec_remove_edge_dfs(", "EV=[]\ndef do_dec_remove_edge_dfs(")
rep("  while len(vc) != 0: ts, trigger, r = delHybridDFS(r, ts, trigger, r)", "  while len(vc) != 0:\n    EV.append(('PASS', r, ts, sorted(vc), trigger, ci[:])); ts, trigger, r = delHybridDFS(r, ts, trigger, r)\n  EV.append(('END',ts,ci[:]))")
i=src.index("def delHybridDFS(u, ts, trigger, r):"); j=src.index("def locateNextTrigger")
body=src[i:j]
body=body.replace("""        f["in_vc"] = u in vc
""","""        f["in_vc"] = u in vc
        EV.append(('enter', u, 'vc' if u in vc else 'tree', ts))
""")
body=body.replace("""          dfs_int[u][1] = ts; dfs_revint[ts] = u; ts += 1
          ci[0] = ts
""","""          dfs_int[u][1] = ts; dfs_revint[ts] = u; ts += 1
          ci[0] = ts
          EV.append(('exit-stamped', u, ts-1))
""")
body=body.replace("""        finished_trigger, finished_r = f["trigger"], f["r"]""","""        EV.append(('exit', u))
        finished_trigger, finished_r = f["trigger"], f["r"]""")
src=src[:i]+body+src[j:]
rep("    v = dfs_revint[ev - 1]\n","    v = dfs_revint[ev - 1]\n    EV.append(('locate', 'trigger', trigger, 'p', p, 'ev', ev, 'after', v))\n")
m = types.ModuleType('m'); exec(compile(src,'d','exec'), m.__dict__)
found=0
for seed in range(3000):
    rnd = random.Random(seed); n = rnd.randint(3,8)
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(1,3*n)): succ[rnd.randint(1,n)].add(rnd.randint(1,n))
    t,I,rev = m.do_dfs([], {v:set(s) for v,s in succ.items()})
    pred = {v:set() for v in succ}
    for a in succ:
        for b in succ[a]: pred[b].add(a)
    es=[(a,b) for a in succ for b in succ[a]]
    if not es: continue
    x,y = random.Random(seed).choice(es)
    succ[x].remove(y); pred[y].remove(x)
    before = {v:tuple(I[v]) for v in I}
    m.EV.clear()
    m.do_dec_remove_edge_dfs(succ,pred,t,I,rev,x,y)
    if sum(1 for e in m.EV if e[0]=='PASS')>=2:
        print("seed",seed,"edge",(x,y),"old",before); 
        for e in m.EV: print("  ",e)
        found+=1
        if found>=2: break
