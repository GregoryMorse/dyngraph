import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
def rep(a,b):
    global src
    assert a in src, a
    src = src.replace(a,b)
rep("def do_dec_remove_edge_dfs(", """G=[0]; LOG=[]; VC0=[None]; C0=[0]; GEO={}
def geo(k): GEO[k]=GEO.get(k,0)+1
def do_dec_remove_edge_dfs(""")
i=src.index("def delHybridDFS(u, ts, trigger, r):"); j=src.index("def locateNextTrigger")
body=src[i:j].replace("dfs_revint[ts] = u; ts += 1","dfs_revint[ts] = u; ts += 1; G[0]=ts")
src=src[:i]+body+src[j:]
rep("  ts = ci[0]\n  trigger, r = locateNextTrigger(trigger, r)","  ts = ci[0]; G[0]=ts; VC0[0]=set(vc); C0[0]=ci[0]\n  trigger, r = locateNextTrigger(trigger, r)")
rep("    v = dfs_revint[ev - 1]\n","""    v = dfs_revint[ev - 1]
    ts_=G[0]
    for w in dfs_int:
      if w in VC0[0] or w == dfs_tree.virtual_root: continue
      if w not in visited and dfs_int[w][0] >= C0[0] and dfs_int[w][0] < ts_: geo("VIOL_unvisited_nonvc_pre_below_ts")
      if w in visited and w in ACTIVE and dfs_int[w][1] < ts_: geo("VIOL_active_post_below_ts")
    geo("checked")
    LOG.append((ev, G[0], ci[0], dfs_int[trigger][0], dfs_int[trigger][1]))
""")
rep("    stack = [{\"u\": u, \"iter\": None, \"in_vc\": False, \"trigger\": trigger, \"r\": r, \"pending_child\": None}]\n","    stack = [{\"u\": u, \"iter\": None, \"in_vc\": False, \"trigger\": trigger, \"r\": r, \"pending_child\": None}]\n    ACT[0] = stack\n")
rep("G=[0]; LOG=[]","ACT=[None]\nclass _A:\n  def __contains__(s,w): return any(f['u']==w for f in (ACT[0] or []))\nACTIVE=_A()\nG=[0]; LOG=[]")
rep("  visited = set()\n  def delHybridDFSRecursive","  visited = set(); ACT[0] = None\n  def delHybridDFSRecursive")
m = types.ModuleType('m'); exec(compile(src,'d','exec'), m.__dict__)
cnt={}
for seed in range(int(sys.argv[1])):
    rnd = random.Random(seed); n = rnd.randint(3,int(sys.argv[2]))
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(1,3*n)): succ[rnd.randint(1,n)].add(rnd.randint(1,n))
    t,I,rev = m.do_dfs([], {v:set(s) for v,s in succ.items()})
    pred = {v:set() for v in succ}
    for a in succ:
        for b in succ[a]: pred[b].add(a)
    for step in range(5):
        es=[(a,b) for a in succ for b in succ[a]]
        if not es: break
        x,y = rnd.choice(es)
        succ[x].remove(y); pred[y].remove(x)
        m.LOG.clear()
        m.do_dec_remove_edge_dfs(succ,pred,t,I,rev,x,y)
        for k,(ev,ts,ci0,tp,tq) in enumerate(m.LOG):
            key = ("first" if k==0 else "later", "ev<ts" if ev<ts else ("ev==ts" if ev==ts else "ev>ts"))
            cnt[key]=cnt.get(key,0)+1
print(cnt, m.GEO)
