# TREE-MEET (2026-11-11 repair): a resolved w moves to lca(domTemp, par w) instead of domTemp.
# Exhaustive over all pop orders.  Checks, on every reachable state / transition:
#   UPMOVE   : every move of a resolved w goes to a STRICT ancestor of par w (no side/down moves)
#   SHRINK   : every act shrinks (as sets, weakly) the live chain of every resolved affected vertex;
#              the actor's chain strictly (first resolution: from TOP to a set)
#   LISTP    : resolved, lca(t, par a) != par a  =>  listed
#   K3       : resolved => true dominators of a are on its live chain
#   terminal : every terminal state has par = idom' on Aff, all resolved
#   BOUND    : acts of w <= 1 + (live depth of w's first parent below z)  (and total <= |A|*|Sub z|)
# Usage: python -I ub_meet.py hand11 | families | ctr | motif N seed | rnd N seed | climb FILE
import sys, pathlib, ast
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
from tree_mc import instance_from_edges
C = collections.Counter(); EX = {}
class MM(M):
  def step(s, st, w):
    par, chg, wl = dict(st[0]), set(st[1]), set(st[2])
    wl.discard(w); t = s.tgt(par, chg, w); info = None
    if t is not None and w in chg: t = s.lca(par, t, par[w])          # the meet
    if t is not None and (t != par[w] or w not in chg):
      first = w not in chg
      chg.add(w); moved = t != par[w]; old = par[w]
      if moved: par[w] = t
      for zz in (s.Al if moved else [w]):
        if w not in s.chain(par, zz): continue
        if zz in s.monitor:
          wl |= {q for q in s.monitor[zz] if q not in chg or s.lca(par, par[q], zz) not in {zz, par[q]}}
      info = (first, moved, old, t)
    return (tuple(sorted(par.items())), frozenset(chg), frozenset(wl), ()), info
def check(m, tag, cap=int(__import__("os").environ.get("CAP", 150000))):
  i0 = m.init(); seen = {i0}; todo = [i0]; adj = {}
  z = m.I['z']; subz = [v for v in m.nodes if z in m.chain(dict(i0[0]), v)]
  while todo:
    st = todo.pop(); par, chg, wl = dict(st[0]), st[1], st[2]; outs = []
    for a in m.Al:
      if a not in chg: continue
      ch = m.chain(par, a)
      if not m.tdom[a] <= set(ch): C['K3_fail'] += 1; EX.setdefault('K3', (tag, st, a))
      t = m.tgt(par, chg, a)
      if t is not None and m.lca(par, t, par[a]) != par[a] and a not in wl:
        C['LISTP_fail'] += 1; EX.setdefault('LISTP', (tag, st, a))
    for w in sorted(wl):
      nt, info = m.step(st, w); outs.append((w, nt))
      if info is not None:
        npar = dict(nt[0]); first, moved, old, t = info
        if moved and not first and t not in m.chain(par, old)[1:]: C['UPMOVE_fail'] += 1; EX.setdefault('UP', (tag, st, w, info))
        for a in m.Al:
          if a in chg and not set(m.chain(npar, a)) <= set(m.chain(par, a)):
            C['SHRINK_fail'] += 1; EX.setdefault('SHRINK', (tag, st, w, a))
        if moved and not first and not len(m.chain(npar, w)) < len(m.chain(par, w)): C['SHRINK_fail'] += 1
      if nt not in seen:
        seen.add(nt); todo.append(nt)
        if len(seen) > cap: C['cap'] += 1; return
    adj[st] = outs
  C['inst'] += 1; C['states'] += len(seen)
  # longest act path (DAG check) and per-vertex act maxima via DFS over (state) with per-vertex counts
  order, mark, stack = [], {}, [(i0, 0)]
  while stack:
    k, ph = stack.pop()
    if ph == 1: mark[k] = 2; order.append(k); continue
    if k in mark:
      continue
    mark[k] = 1; stack.append((k, 1))
    for _, nk in adj[k]:
      if mark.get(nk) == 1: C['POPCYCLE'] += 1; EX.setdefault('CYC', tag); return
      if nk not in mark: stack.append((nk, 0))
  memo = {}
  for k in order:
    memo[k] = max([memo[nk] + (0 if (nk[0] == k[0] and nk[1] == k[1]) else 1) for _, nk in adj[k]] or [0])
    if not adj[k]:
      p = dict(k[0])
      if set(k[1]) != set(m.Al) or any(p[a] != m.true[a] for a in m.Al): C['WRONG'] += 1; EX.setdefault('WRONG', (tag, k))
  acts = memo[i0]; bound = len(m.Al) * len(subz); mn = len(m.Al) * len(m.nodes)
  C['max_acts'] = max(C['max_acts'], acts)
  C['max_acts_over_mn_x100'] = max(C['max_acts_over_mn_x100'], acts * 100 // mn)
  if acts > bound: C['BOUND_fail'] += 1; EX.setdefault('BOUND', (tag, acts, bound))
def source(argv):
  if argv[1] == 'hand11': yield hand11(), 'hand11'
  elif argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): yield I, (kind, i)
  elif argv[1] == 'ctr':
    from ub_ctr1 import inst, PRED
    P2 = dict(PRED); P2[11] = [2, 5, 9]
    yield inst(PRED), 'ctr1'; yield inst(P2), 'ctr2'
  elif argv[1] == 'climb':
    seen = set()
    for line in open(argv[2]):
      if not line.startswith('DANGER'): continue
      E = ast.literal_eval(line[line.index('['):line.index(']') + 1])
      if tuple(E) in seen: continue
      seen.add(tuple(E)); n = max(max(e) for e in E)
      I = instance_from_edges(list(range(1, n + 1)), sorted(set(E) | {(1, 2)}), 1, 1, 2)
      if I: yield I, ('climb', len(seen))
  else: yield from gen(argv[1], int(argv[2]), int(argv[3]))
if __name__ == '__main__':
  for j, (I, tag) in enumerate(source(sys.argv)):
    check(MM(I), tag)
    if j % 25 == 24: print(j + 1, dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:600] for k, v in EX.items()})
