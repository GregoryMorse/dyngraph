# Literal transcription of dominators.py METHOD_TREE_SGL loop (lines 205-247) with a forced pop order.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import sys, collections
import dominators as D
from ub_model import M
from tree_mc import instance_from_edges
def build(V, E, r, x, y):
  succ = {v: set() for v in V}; pred = {v: set() for v in V}
  dom_tree, jsucc = D.init_dom(r)
  for a, b in E:
    succ[a].add(b); pred[b].add(a); D.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, a, b)
  succ[x].discard(y); pred[y].discard(x)
  if x != dom_tree.pred[y]: jsucc[x].discard(y)
  z = dom_tree.pred[y]
  domAffected = {w for w in {y} | D.compute_idf(dom_tree, jsucc, [y]) if dom_tree.level[w] == dom_tree.level[y]}
  return succ, pred, dom_tree, z, domAffected
def run(succ, pred, dom_tree, z, domAffected, order, watch=None):
  changes = {x for x in domAffected}
  pseudoAffected, monitor, changed = {}, {}, set()
  def calcDoms(x, pseudoDom):
    nextPseudo = x if x in domAffected else pseudoDom
    for y in dom_tree.succ[x]: calcDoms(y, nextPseudo)
    if not pseudoDom is None: pseudoAffected[x] = pseudoDom
  calcDoms(z, None)
  for w in domAffected:
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      q = p if not p in pseudoAffected else pseudoAffected[p]
      if q != w and q in domAffected:
        if not q in monitor: monitor[q] = set()
        monitor[q].add(w)
  def domtemp(w):
    domTemp = None
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      d = p if not p in pseudoAffected or pseudoAffected[p] in changed else pseudoAffected[p]
      if d in domAffected and not d in changed: continue
      domTemp = d if domTemp is None else dom_tree.lca(domTemp, d)
    return domTemp
  for w in order:
    assert w in changes, ('not listed', w)
    changes.discard(w)
    domTemp = domtemp(w)
    if not domTemp is None and (domTemp != dom_tree.pred[w] or not w in changed):
      changed.add(w)
      moved = domTemp != dom_tree.pred[w]
      if moved: dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(domTemp, w)
      for zz in (domAffected if moved else (w,)):
        if not dom_tree.isAncestor(zz, w): continue
        if zz in monitor:
          changes |= {x for x in monitor[zz] if not x in changed or not dom_tree.lca(dom_tree.pred[x], zz) in {zz, dom_tree.pred[x]}}
  unl = {x: domtemp(x) for x in changed if x not in changes and domtemp(x) != dom_tree.pred[x]}
  return {x: dom_tree.pred[x] for x in domAffected}, sorted(changes), unl
if __name__ == '__main__':
  pred = {2: [3], 3: [1, 2], 4: [2, 3], 5: [2, 4, 10], 6: [2, 3], 7: [2, 5, 6], 8: [2, 5, 6], 9: [2, 7, 8], 10: [1, 2], 11: [9, 2]}
  E = sorted({(p, a) for a, ps in pred.items() for p in ps} | {(1, 2)})
  V = list(range(1, 12))
  m = M(instance_from_edges(V, E, 1, 1, 2))
  # BFS in the model for a state with an unlisted unstable vertex
  i0 = m.init(); prev = {i0[:3]: None}; q = collections.deque([i0]); target = None
  while q:
    st = q.popleft(); par, chg, wl = dict(st[0]), st[1], st[2]
    if any(a in chg and a not in wl and m.tgt(par, chg, a) not in (None, par[a]) for a in m.Al): target = st; break
    for w in sorted(wl):
      nt, _ = m.step(st, w)
      if nt[:3] not in prev: prev[nt[:3]] = (st[:3], w); q.append(nt)
  tr = []; k = target[:3]
  while prev[k] is not None: k, w = prev[k]; tr.append(w)
  order = tr[::-1]; print('pop order', order)
  succ, pr, dt, z, A = build(V, E, 1, 1, 2)
  par, wl, unl = run(succ, pr, dt, z, A, order)
  print('python state: par', par, 'worklist', wl, 'unlisted unstable {x: domTemp}', unl)
  print('model  state: par', dict(target[0]), 'worklist', sorted(target[2]))
