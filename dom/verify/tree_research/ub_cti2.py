# CTI search for the ghost-augmented invariant set on phase-2 trees (all affected resolved):
#   K3, DS, H-ORD (a support order exists), BETA (beta(par a)+1 <= kappa(a)), INV (side => beta(t)+2 <= kappa),
#   LISTP (pre => listed), LISTD (down => unlisted).
# The worklist is the largest one allowed (pre + stable) and kappa the smallest one allowed, i.e. the hardest case.
# For every listed pre-wanting w, take the act (with the Python monitor) and re-check everything.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import itertools, collections, os, time
from ub_model import M, instances
from ub_props import props
from ub_laws import want
V = collections.Counter(); EX = {}
AMAX = int(os.environ.get('AMAX', 5)); NMAX = int(os.environ.get('NMAX', 9))
def olddepth(m):
  d = {}
  for v in m.nodes:
    k = 0; u = v
    while u is not None: k += 1; u = m.old[u]
    d[v] = k
  return d
def horder(m, par, chg):
  placed = set(); rest = set(m.Al)
  def ok_region(u):
    b = m.block.get(u); return b is None or b in placed
  while rest:
    nxt = [a for a in rest if ok_region(par[a]) and any(ok_region(d) for d in m.D(par, chg, a))]
    if not nxt: return False
    placed |= set(nxt); rest -= set(nxt)
  return True
def run(m):
  od = olddepth(m); z = m.I['z']; chg = frozenset(m.A)
  def beta(kap, u):
    c = m.block.get(u)
    return od[u] if c is None else kap[c] + od[u] - od[c]
  def check(par, wl, kap, tag):
    P = props(m, par, chg, ('K3', 'DS', 'STAT'))
    if P is None: return ['CYCLE']
    bad = [k for k, v in P.items() if not v]
    for a in m.Al:
      kd, t = want(m, par, chg, a)
      if beta(kap, a) < beta(kap, par[a]) + 1: bad.append('BETA')
      if kd == 'side' and beta(kap, t) + 2 > kap[a]: bad.append('INV')
      if kd in ('up', 'side') and a not in wl: bad.append('LISTP')
      if kd == 'down' and a in wl: bad.append('LISTD')
    return bad
  choices = {a: [v for v in m.nodes if v != a and m.block.get(v) != a] for a in m.Al}
  for combo in itertools.product(*[choices[a] for a in m.Al]):
    par = dict(zip(m.Al, combo))
    if any(m.chain(par, a) is None for a in m.Al): continue
    if not horder(m, par, chg): continue
    P = props(m, par, chg, ('K3', 'DS', 'STAT'))
    if P is None or not all(P.values()): continue
    W = {a: want(m, par, chg, a) for a in m.Al}
    wl = frozenset(a for a in m.Al if W[a][0] in (('up', 'side') if os.environ.get('WLMIN') else ('up', 'side', 'stable')))
    kap = {a: od[z] + 1 for a in m.Al}
    for _ in range(len(m.Al) + 2):
      for a in m.Al:
        need = beta(kap, par[a]) + 1
        if W[a][0] == 'side': need = max(need, beta(kap, W[a][1]) + 2)
        kap[a] = max(kap[a], need)
    if check(par, wl, kap, None): V['bad_start'] += 1; continue
    V['inv_states'] += 1
    for w in m.Al:
      kd, t = W[w]
      if kd not in ('up', 'side'): continue
      st = (tuple(sorted(par.items())), chg, wl, ())
      nt, info = m.step(st, w)
      k2 = dict(kap); k2[w] = beta(kap, t) + 1
      if not k2[w] < kap[w]: V['CTI_NET'] += 1
      p2 = dict(nt[0])
      for b in check(p2, nt[2], k2, None):
        V['CTI_' + b] += 1
        EX.setdefault(b, (sorted(par.items()), sorted(wl), w, t, kap, {a: sorted(m.D(par, chg, a)) for a in m.Al}, {x: m.old[x] for x in m.old}))
N = int(os.environ.get('N', 300)); K = int(os.environ.get('K', 7)); EXT = int(os.environ.get('EXT', 5))
t0 = time.time()
for kind in sys.argv[1:]:
  for I in instances(kind, N, K, 0 if kind == 'rnd' else EXT):
    if not (AMAX - 1 <= len(I['A']) <= AMAX) or len(I['old']) > NMAX: continue
    m = M(I); V['inst'] += 1; run(m)
    if time.time() - t0 > float(os.environ.get('TL', 1e9)): break
print(dict(V))
for k, v in EX.items(): print(k, v)
