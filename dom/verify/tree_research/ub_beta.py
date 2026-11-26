# Virtual depth.  kappa(a) (ghost) := beta(t)+1 at a's last act; beta(top u) = old depth; beta(u in block c) =
# base(c) + (old depth of u - old depth of c), base(c) = kappa(c) if c resolved else depth(z)+1.
# BETA: beta(u) >= beta(par u)+1.  NET: a repeat act lowers kappa strictly.  BMON: beta(t(v)) never increases.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def olddepth(m):
  d = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    d[v] = k
  return d
def run(m, tag, cap=60000):
  od = olddepth(m); z = m.I['z']
  def beta(kap, u):
    c = m.block.get(u)
    if c is None: return od[u]
    return kap.get(c, od[z] + 1) + od[u] - od[c]
  i0 = m.init(); s0 = (i0[0], i0[1], i0[2], ()); seen = {s0}; todo = [s0]
  while todo:
    st = todo.pop(); par, chg = dict(st[0]), st[1]; kap = dict(st[3])
    for a in m.Al:
      if beta(kap, a) < beta(kap, par[a]) + 1: C['BETA_fail'] += 1; EX.setdefault('BETA', (tag, st[0], kap, a))
    tb = {v: m.tgt(par, chg, v) for v in m.Al}
    for v in kap:
      bt = beta(kap, tb[v]) + 1
      down = tb[v] != par[v] and par[v] in m.chain(par, tb[v])
      if bt > kap[v] and down: C['K1_down'] += 1
      elif bt > kap[v]: C['K1_fail'] += 1; EX.setdefault('K1', (tag, st[0], kap, v))
      elif bt == kap[v] and tb[v] != par[v]:
        C['K2_fail'] += 1; EX.setdefault('K2', (tag, st[0], kap, v, v in st[2]))
        if v in st[2]: C['K2_listed'] += 1
    for w in sorted(st[2]):
      nt, info = m.step((st[0], st[1], st[2], ()), w)
      k2 = kap
      if info is not None:
        t = tb[w]; nk = beta(kap, t) + 1
        if w in kap:
          C['repeat'] += 1
          if not nk < kap[w]: C['NET_fail'] += 1; EX.setdefault('NET', (tag, st[0], kap, w, t))
        k2 = dict(kap); k2[w] = nk
        npar, nchg = dict(nt[0]), nt[1]
        for v in m.Al:
          if tb[v] is None: continue
          t2 = m.tgt(npar, nchg, v)
          if beta(k2, t2) > beta(kap, tb[v]): C['BMON_fail'] += 1; EX.setdefault('BMON', (tag, st[0], kap, w, v))
      ns = (nt[0], nt[1], nt[2], tuple(sorted(k2.items())))
      if ns not in seen:
        seen.add(ns); todo.append(ns)
        if len(seen) > cap: C['cap'] += 1; return
  C['inst'] += 1; C['states'] += len(seen)
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  else:
    for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))):
      run(M(I), tag)
      if j % 20 == 19: print(dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:700] for k, v in EX.items()})
