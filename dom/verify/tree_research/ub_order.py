# Is there a FIXED order behind TREE?  Collect, over all reachable states, the parent edges par(v)->v
# and the move edges t->oldpar (a move w: oldpar -> t), and test acyclicity of their union; also test
# whether par(v) is always an ancestor of v in a DFS tree of the post-deletion graph.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_cyc import graph
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def acyclic(V, E):
  indeg = collections.Counter(b for a, b in E); out = collections.defaultdict(list)
  for a, b in E: out[a].append(b)
  q = [v for v in V if indeg[v] == 0]; n = 0
  while q:
    v = q.pop(); n += 1
    for b in out[v]:
      indeg[b] -= 1
      if indeg[b] == 0: q.append(b)
  return n == len(V)
def dfs_anc(m, rev):
  par = {m.r: None}; st = [m.r]; seen = {m.r}
  def rec(u):
    for v in sorted(m.succ[u], reverse=rev):
      if v not in seen and (v in m.old or v == m.r): seen.add(v); par[v] = u; rec(v)
  sys.setrecursionlimit(10000); rec(m.r)
  anc = {}
  for v in par:
    s = set(); u = par[v]
    while u is not None: s.add(u); u = par[u]
    anc[v] = s
  return anc
def run(m, tag):
  try: root, adj = graph(m, cap=60000)
  except (RecursionError, TypeError): C['skip'] += 1; return
  C['inst'] += 1
  Ep, Em = set(), set()
  for k, outs in adj.items():
    par = dict(k[0])
    for a in m.Al: Ep.add((par[a], a))
    for w, nk in outs:
      np_ = dict(nk[0])
      if np_[w] != par[w]: Em.add((np_[w], par[w]))
  V = set(m.nodes)
  if not acyclic(V, Ep): C['PAR_CYC'] += 1; EX.setdefault('PAR', tag)
  if not acyclic(V, Ep | Em): C['PARMOVE_CYC'] += 1; EX.setdefault('PM', tag)
  for rev in (False, True):
    anc = dfs_anc(m, rev)
    if any(p not in anc.get(v, ()) for p, v in Ep): C['DFS_FAIL_%d' % rev] += 1
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  else:
    for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))):
      run(M(I), tag)
      if j % 20 == 19: print(dict(C), flush=True)
  print(dict(C)); print(EX)
