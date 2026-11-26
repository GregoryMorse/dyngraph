# Phase-2 CTI search with staged filtering; |A| up to AMAX.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import sys, itertools, collections, os, time
from ub_model import M, instances
from ub_props import props
W = sys.argv[1].split(','); V = collections.Counter(); EX = {}
AMAX = int(os.environ.get('AMAX', 6)); NMAX = int(os.environ.get('NMAX', 9))
cheap = [x for x in ('NC', 'ND', 'STAT', 'PA') if x in W]
mid = [x for x in ('R1', 'FORK2', 'IQI', 'IQ') if x in W]
dear = [x for x in ('K3', 'DS') if x in W]
def ok(m, par, chg, names):
  if not names: return True
  P = props(m, par, chg, names)
  return P is not None and all(P.values())
def run(m):
  chg = frozenset(m.A)
  choices = {a: [v for v in m.nodes if v != a and m.block.get(v) != a] for a in m.Al}
  for combo in itertools.product(*[choices[a] for a in m.Al]):
    par = dict(zip(m.Al, combo))
    if any(m.chain(par, a) is None for a in m.Al): continue
    if not ok(m, par, chg, cheap) or not ok(m, par, chg, mid) or not ok(m, par, chg, dear): continue
    V['inv_states'] += 1
    for w in m.Al:
      t = m.tgt(par, chg, w)
      if t is None or t == par[w]: continue
      p2 = dict(par); p2[w] = t
      P2 = props(m, p2, chg, W)
      if P2 is None: V['CTI_cycle'] += 1; continue
      for k, v in P2.items():
        if not v:
          V['CTI_' + k] += 1
          EX.setdefault(k, (sorted(par.items()), w, t, {a: sorted(m.D(par, chg, a)) for a in m.Al}, {x: m.old[x] for x in m.old}, {a: m.true[a] for a in m.Al}))
N = int(os.environ.get('N', 300)); K = int(os.environ.get('K', 7)); EXT = int(os.environ.get('EXT', 5)); ST = int(os.environ.get('ST', 0))
t0 = time.time()
for kind in sys.argv[2:]:
  for I in instances(kind, N, K, 0 if kind == 'rnd' else EXT, ST):
    if not (AMAX - 1 <= len(I['A']) <= AMAX) or len(I['old']) > NMAX: continue
    m = M(I); V['inst'] += 1; run(m)
    if time.time() - t0 > float(os.environ.get('TL', 1e9)): break
print(dict(V))
for k, v in EX.items(): print(k, v)
