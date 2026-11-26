# Check whether the reachable state graph (ghost H stripped) has a cycle, i.e. a non-terminating pop order.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import sys
from ub_model import M
from tree_mc import instance_from_edges
def strip(st): return st[:3]
def graph(m, cap=3000000):
  i0 = m.init(); seen = {strip(i0): i0}; todo = [i0]; adj = {}
  while todo:
    if len(seen) > cap: raise RecursionError('cap')
    st = todo.pop(); k = strip(st); adj[k] = []
    for w in sorted(st[2]):
      nt, _ = m.step(st, w); nk = strip(nt); adj[k].append((w, nk))
      if nk not in seen: seen[nk] = nt; todo.append(nt)
  return strip(i0), adj
def find_cycle(adj, root):
  color = {}; stack = [(root, iter(adj[root]))]; color[root] = 1; path = [root]; wpath = []
  while stack:
    node, it = stack[-1]
    nxt = next(it, None)
    if nxt is None:
      color[node] = 2; stack.pop(); path.pop(); wpath and wpath.pop(); continue
    w, nk = nxt
    if nk == node: continue  # self-loop = pop that changes nothing except wl; impossible (wl shrinks) unless re-add
    c = color.get(nk, 0)
    if c == 1:
      i = path.index(nk); return path[i:], wpath[i:] + [w]
    if c == 0:
      color[nk] = 1; stack.append((nk, iter(adj[nk]))); path.append(nk); wpath.append(w)
  return None
if __name__ == '__main__':
  pred = {2: [3], 3: [1, 2], 4: [2, 3], 5: [2, 4, 10], 6: [2, 3], 7: [2, 5, 6], 8: [2, 5, 6], 9: [2, 7, 8], 10: [1, 2], 11: [9, 2]}
  E = sorted({(p, a) for a, ps in pred.items() for p in ps} | {(1, 2)})
  m = M(instance_from_edges(list(range(1, 12)), E, 1, 1, 2))
  root, adj = graph(m)
  term = [k for k, v in adj.items() if not v]
  print('states', len(adj), 'terminals', len(term), 'wrong', sum(any(dict(k[0])[a] != m.true[a] for a in m.Al) for k in term))
  cyc = find_cycle(adj, root)
  print('cycle', None if cyc is None else (len(cyc[0]), cyc[1]))
  if cyc:
    for s in cyc[0]: print(' ', dict(s[0]), sorted(s[2]))
