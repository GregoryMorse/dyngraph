# The deepening configuration: w listed and side-wanting, pi in chain(t_w) \ chain(par w), pi strictly below
# fork = lca(par w, t_w); v resolved, v not in liveSub(w), par v = pi, with an image in liveSub(w).
# CONF_pre: v also pre-wanting (the move would make v down-wanting).  Static check on reachable states.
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
    for w in wl:
      kd, tw = want(m, par, chg, w)
      if kd != 'side': continue
      cw = m.chain(par, tw); cp = set(m.chain(par, par[w])); fork = m.lca(par, par[w], tw)
      X = {u for u in m.nodes if w in m.chain(par, u)}
      for pi in cw[:cw.index(fork)]:
        for v in chg:
          if v in X or par[v] != pi: continue
          if not any(d in X for d in m.D(par, chg, v)): continue
          kv, _ = want(m, par, chg, v)
          C['CONF_' + kv] += 1
          C['tw==pi' if tw == pi else 'tw<pi'] += 1
          outs = [d for d in m.D(par, chg, v) if d not in X]
          lo = None
          for d in outs: lo = d if lo is None else m.lca(par, lo, d)
          b = tw if lo is None else m.lca(par, lo, tw)
          if b != pi: C['BAD_b_below_pi_' + kv] += 1; EX.setdefault('BAD', (tag, k[0], w, v, pi, b))
          if kv in ('up', 'side'): EX.setdefault('CONF', (tag, k[0], sorted(chg), sorted(wl), w, v))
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
