import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
def rep(a,b):
    global src
    assert a in src, a
    src = src.replace(a,b)
rep("def do_dec_remove_edge_dfs(", """ACT=[None]; ROOTS=set(); GEO={}; ST={}
def geo(k): GEO[k]=GEO.get(k,0)+1
def do_dec_remove_edge_dfs(""")
rep("  visited = set()\n  def delHybridDFSRecursive", """  visited = set(); ACT[0] = None; ROOTS.clear()
  ST.clear(); ST['vc0']=None
  def chk(tag, u):
    ts = ST['ts']; c0 = ST['c0']; vc0 = ST['vc0']
    geo('chk_'+tag)
    act = [f['u'] for f in (ACT[0] or [])]
    for w in dfs_int:
      if w == dfs_tree.virtual_root: continue
      if w not in vc0 and w not in visited and dfs_int[w][0] >= c0 and dfs_int[w][0] < ts: geo('VIOL_I2a_unvisited_pre_below_ts')
      if w in visited and w in act and w != u and dfs_int[w][1] < ts and (ci[1] is None or True): geo('VIOL_I2b_active_post_below_ts')
    root0 = (ACT[0] or [{'u':None}])[0]['u']
    for w in visited:
      ROOTS.add(root0)
      if w in ROOTS or w == u: continue
      p = dfs_tree.pred.get(w) if hasattr(dfs_tree.pred,'get') else None
      if p is not None and p != dfs_tree.virtual_root and p not in visited: geo('VIOL_VP_visited_parent_unvisited')
      geo('vp_checked')
    if tag == 'exit':
      for v in succ[u]:
        if not (v in visited or dfs_int[v][0] < c0): geo('VIOL_I5_exit_with_unvisited_succ')
  def delHybridDFSRecursive""")
i=src.index("def delHybridDFS(u, ts, trigger, r):"); j=src.index("def locateNextTrigger")
body=src[i:j]
body=body.replace("""    stack = [{"u": u, "iter": None, "in_vc": False, "trigger": trigger, "r": r, "pending_child": None}]
""","""    stack = [{"u": u, "iter": None, "in_vc": False, "trigger": trigger, "r": r, "pending_child": None}]
    ACT[0] = stack
""")
body=body.replace("""        f["in_vc"] = u in vc
""","""        ST['ts']=ts; chk('enter', u)
        f["in_vc"] = u in vc
""")
body=body.replace("""          dfs_int[u][1] = ts; dfs_revint[ts] = u; ts += 1
          ci[0] = ts
""","""          dfs_int[u][1] = ts; dfs_revint[ts] = u; ts += 1
          ci[0] = ts
          ST['ts']=ts; chk('exit', u)
""")
src=src[:i]+body+src[j:]
rep("  ts = ci[0]\n  trigger, r = locateNextTrigger(trigger, r)","  ts = ci[0]; ST['c0']=ci[0]; ST['ts']=ts; ST['vc0']=set(vc)\n  trigger, r = locateNextTrigger(trigger, r)")
m = types.ModuleType('m'); exec(compile(src,'d','exec'), m.__dict__)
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
        m.do_dec_remove_edge_dfs(succ,pred,t,I,rev,x,y)
print(m.GEO)
