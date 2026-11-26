# The gathering configuration: w listed and side-wanting; v resolved, v not in liveSub(w), with an image in
# liveSub(w); after w moves, all of v's images lie strictly below pi = par v (v would become down-wanting).
# Report v's current want and whether v is listed.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M, instances
from ub_cyc import graph
from ub_laws import gen, hand11, want
C = collections.Counter(); EX = {}
def run(m, tag):
  try: root, adj = graph(m, cap=60000)
  except RecursionError: C['cap'] += 1; return
  C['inst'] += 1
  for k, outs in adj.items():
    par, chg, wl = dict(k[0]), k[1], k[2]
    for w, nk in outs:
      if nk[0] == k[0]: continue
      kw, tw = want(m, par, chg, w)
      X = {u for u in m.nodes if w in m.chain(par, u)}
      npar, nchg = dict(nk[0]), nk[1]
      for v in chg:
        if v == w or v in X or not any(d in X for d in m.D(par, chg, v)): continue
        kv0, _ = want(m, par, chg, v); kv1, _ = want(m, npar, nchg, v)
        if kv1 == 'down' and kv0 != 'down':
          key = 'GATHER_w%s_v%s_%s' % (kw, kv0, 'L' if v in wl else '-')
          C[key] += 1; EX.setdefault(key, (tag, k[0], sorted(chg), sorted(wl), w, v))
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  print(dict(C)); print({k: str(v)[:600] for k, v in EX.items()})
