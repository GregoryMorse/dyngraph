# HIST-UP* (exhaustive, all pop orders, with ghost): at every repeat move of w the new target t was a strict
# ancestor of par w at some time since w's last act.  Ghost G[w] = union of chain(par w) over that interval
# (reset at each act of w).  HIST-UP* implies TreeNET.  Also counts side moves.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def explore(m, tag, cap=80000, extra=None):
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    s = todo.pop(); par = dict(s[0]); G = dict(s[3])
    if extra: extra(m, s, G)
    for w in sorted(s[2]):
      nt, info = m.step((s[0], s[1], s[2], ()), w)
      if info is not None and not info[0] and info[1]:
        C['rep'] += 1
        if info[3] not in m.chain(par, info[2]): C['side'] += 1
        if info[3] not in G[w]: C['HU_fail'] += 1; EX.setdefault('HU', (tag, s[0], w, info))
      npar = dict(nt[0]); G2 = {}
      for a in nt[1]:
        cur = frozenset(m.chain(npar, npar[a]))
        G2[a] = cur if (info is not None and a == w) else G.get(a, frozenset()) | cur
      ns = (nt[0], nt[1], nt[2], tuple(sorted(G2.items())))
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
def source(argv):
  if argv[1] == 'hand11': yield hand11(), 'hand11'
  elif argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): yield I, (kind, i)
  elif argv[1] == 'flat':
    from ub_flat import flat
    yield from flat(int(argv[2]), int(argv[3]))
  else: yield from gen(argv[1], int(argv[2]), int(argv[3]))
if __name__ == '__main__':
  for j, (I, tag) in enumerate(source(sys.argv)):
    explore(M(I), tag)
    if j % 25 == 24: print(j + 1, dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:800] for k, v in EX.items()})
