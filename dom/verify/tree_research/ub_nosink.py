# NOSINK: for resolved v and any resolved w with v not in liveSub(w) and an image of v in liveSub(w),
# t_w is not a strict descendant of par v.  Split by w listed / unlisted and by v's want.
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
  for k in adj:
    par, chg, wl = dict(k[0]), k[1], k[2]
    for w in chg:
      kw, tw = want(m, par, chg, w)
      X = {u for u in m.nodes if w in m.chain(par, u)}
      cw = m.chain(par, tw)
      for v in chg:
        if v in X or not any(d in X for d in m.D(par, chg, v)): continue
        pi = par[v]
        if pi in cw and pi != tw:
          kv, _ = want(m, par, chg, v)
          key = 'SINK_w%s_%s_v%s' % ('L' if w in wl else '-', kw, kv)
          C[key] += 1; EX.setdefault(key, (tag, k[0], sorted(wl), w, v))
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  else:
    for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))):
      run(M(I), tag)
      if j % 20 == 19: print(dict(C), flush=True)
  print(dict(C)); print({k: str(v)[:500] for k, v in EX.items()})
