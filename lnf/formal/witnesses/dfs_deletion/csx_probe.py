import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
def rep(a,b):
    global src
    assert a in src, a
    src = src.replace(a,b)
rep("def do_dec_remove_edge_dfs(", """ACT=[None]; GEO={}; ST={}
def geo(k): GEO[k]=GEO.get(k,0)+1
def do_dec_remove_edge_dfs(""")
rep("  visited = set()\n  def delHybridDFSRecursive", """  visited = set(); ACT[0] = None
  ST.clear(); ST['vc0']=None
  def chk(tag, u):
    ts = ST['ts']; c0 = ST['c0']; c0_all = ST['c0']; vc0 = ST['vc0']
    geo('chk_'+tag)
    if tag=='exit' and u != dfs_tree.virtual_root:
      _old = ST['old']
      if u in vc0: geo('cs_exit_V0')
      else:
        geo('cs_exit_nonV0')
        for _w in _old:
          if _w == dfs_tree.virtual_root or _w in vc0: continue
          if _old[u][0] <= _old[_w][0] and _old[_w][1] <= _old[u][1]:
            if _old[_w][0] < c0: continue
            geo('cs_desc_checked')
            if _w not in visited: geo('CS_VIOL_desc_unvisited')
        for _w in _old:
          if _w == dfs_tree.virtual_root or _w in vc0: continue
          if c0 <= _old[_w][0] <= _old[u][1]:
            geo('csx_checked')
            if _w not in visited: geo('CSX_VIOL')
        # all non-V0 with old pre in [c0, old pre u] visited
        for _w in _old:
          if _w == dfs_tree.virtual_root or _w in vc0: continue
          if c0 <= _old[_w][0] <= _old[u][0] and _w not in visited: geo('CS_VIOL_prefix_unvisited')
    act = [f['u'] for f in (ACT[0] or [])]
    for w in dfs_int:
      if w == dfs_tree.virtual_root: continue
      if w not in vc0 and w not in visited and dfs_int[w][0] >= c0 and dfs_int[w][0] < ts: geo('VIOL_I2a_unvisited_pre_below_ts')
      if w in visited and w in act and w != u and dfs_int[w][1] < ts and (ci[1] is None or True): geo('VIOL_I2b_active_post_below_ts')
    old = ST['old']
    geo('pc_moment')
    for w in visited:
      if w in vc0 or w == dfs_tree.virtual_root: continue
      for z in old:
        if z == dfs_tree.virtual_root or z in vc0 or z in visited: continue
        if old[z][0] >= c0_all and old[z][0] < old[w][0] :
          geo('VIOL_PC_visited_has_unvisited_earlier_nonvc')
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
rep("  ts = ci[0]\n  trigger, r = locateNextTrigger(trigger, r)","  ts = ci[0]; ST['c0']=ci[0]; ST['ts']=ts; ST['vc0']=set(vc); ST['old']={k:tuple(v) for k,v in dfs_int.items()}\n  trigger, r = locateNextTrigger(trigger, r)")
RELOC = open('reloc3_snippet.txt').read()
rep('  def locateNextTrigger(trigger, r):'+chr(10), '  def locateNextTrigger(trigger, r):'+chr(10)+'    _ot = trigger'+chr(10))
rep('    v = dfs_revint[ev - 1]'+chr(10), '    v = dfs_revint[ev - 1]'+chr(10) + RELOC)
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
