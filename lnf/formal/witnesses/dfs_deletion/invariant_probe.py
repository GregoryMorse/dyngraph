import sys, random, types
sys.path.insert(0,'D:/Source/Repos/dyngraph')
src = open('D:/Source/Repos/dyngraph/dfs.py').read()
def rep(a,b):
    global src
    assert a in src, a
    src = src.replace(a,b)
rep("def do_dec_remove_edge_dfs(", '''class CI:
  def __init__(s,l): s.l=l; s.i=0
  def __iter__(s): return s
  def __next__(s):
    if s.i>=len(s.l): raise StopIteration
    s.i+=1; return s.l[s.i-1]
ACT=[None]; VIOL={}
def viol(k): VIOL[k]=VIOL.get(k,0)+1
def do_dec_remove_edge_dfs(''')
rep("return iter(dfs_tree.root_succ)","return CI(dfs_tree.root_succ)")
rep("return iter(dfs_tree.succ[u0])","return CI(dfs_tree.succ[u0])")
rep('''    stack = [{"u": u, "iter": None, "in_vc": False, "trigger": trigger, "r": r, "pending_child": None}]
''','''    stack = [{"u": u, "iter": None, "in_vc": False, "trigger": trigger, "r": r, "pending_child": None}]
    ACT[0] = stack
''')
rep('''        if child == f["trigger"]:
          if len(vc) == 0:''','''        if child == f["trigger"]:
          viol("pending_hit_" + ("graph" if f["in_vc"] else "tree"))
          if len(vc) == 0:''')
rep('''        if range_overlap(dfs_int[v], ci) or v in vc:
          f["pending_child"] = v''','''        if range_overlap(dfs_int[v], ci) or v in vc:
          viol("tree_child")
          if v in vc: viol("tree_vc_child")
          if v in visited: viol("VIOL_tree_child_visited")
          if v in vc and v != f["trigger"]: viol("VIOL_tree_vc_child_not_trigger")
          f["pending_child"] = v''')
rep('''    if v == p: dfs_tree.add_edge_first(p, trigger)
    else: dfs_tree.add_edge_after(p, trigger, v)''','''    L = dfs_tree.root_succ if p == dfs_tree.virtual_root else dfs_tree.succ[p]
    pos = 0 if v == p else L.index(v)+1
    for fr in (ACT[0] or []):
      it = fr['iter']
      if isinstance(it, CI) and it.l is L and not fr['in_vc']:
        viol("active_list_insert")
        if pos == it.i: viol("pos_eq_cursor")
        if pos < it.i: viol("VIOL_insert_before_cursor")
    if v == p: dfs_tree.add_edge_first(p, trigger)
    else: dfs_tree.add_edge_after(p, trigger, v)''')
rep('''  visited = set()
  def delHybridDFSRecursive''','''  visited = set(); ACT[0] = None
  def delHybridDFSRecursive''')
m = types.ModuleType('m'); exec(compile(src,'d','exec'), m.__dict__)
tot=0
for seed in range(int(sys.argv[1])):
    rnd = random.Random(seed); n = rnd.randint(3,int(sys.argv[2]))
    succ = {v:set() for v in range(1,n+1)}
    for _ in range(rnd.randint(1,3*n)): succ[rnd.randint(1,n)].add(rnd.randint(1,n))
    t,I,rev = m.do_dfs([], {v:set(s) for v,s in succ.items()})
    pred = {v:set() for v in succ}
    for a in succ:
        for b in succ[a]: pred[b].add(a)
    for step in range(6):
        es=[(a,b) for a in succ for b in succ[a]]
        if not es: break
        x,y = rnd.choice(es)
        succ[x].remove(y); pred[y].remove(x)
        m.do_dec_remove_edge_dfs(succ,pred,t,I,rev,x,y); tot+=1
print(tot, m.VIOL)
