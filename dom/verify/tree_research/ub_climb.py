# Hill-climbing search for instances that stress the open TreeNET cases.  Score = gathering events on the
# full reachable state graph (ghost-free):
#   deep  : an act deepens a resolved bystander's target (t(v) moves strictly down its own chain)
#   danger: a deepening of a LISTED v whose new target is strictly below par v or incomparable with it,
#           or a gather-exit (a down-wanting v's target leaves Sub(par v))
#   viol  : a listed down-wanting vertex (LISTD) or a down move
# Mutations add/remove one pred edge (the deleted edge stays (1,2)).  Any instance with danger > 0 is printed.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections, os
from ub_model import M
from ub_laws import want, HAND11
from tree_mc import instance_from_edges
def evaluate(E, n, cap=30000):
  I = instance_from_edges(list(range(1, n + 1)), sorted(E), 1, 1, 2)
  if I is None or len(I['A']) < 3: return None
  m = M(I); S = collections.Counter(); ex = []
  def trans(st, h, nt, info):
    if info is None: return
    par, chg, wl = dict(st[0]), st[1], st[2]; npar, nchg, nwl = dict(nt[0]), nt[1], nt[2]
    if not info[0]:
      kd, _ = want(m, par, chg, h)
      if kd == 'down': S['viol'] += 1
    for v in chg:
      if v == h: continue
      t0 = m.tgt(par, chg, v); t1 = m.tgt(npar, nchg, v); P = par[v]
      if t1 is None or t0 is None: continue
      if t1 != t0 and t0 in m.chain(npar, t1):
        S['deep'] += 1
        inP = P in m.chain(npar, t1) and t1 != P; side = not (P in m.chain(npar, t1)) and t1 not in m.chain(npar, P)
        if v in nwl and (inP or side): S['danger'] += 1; ex.append(('deep', st[0], h, v))
      if t0 != P and P in m.chain(par, t0) and P not in m.chain(npar, t1) and t1 not in m.chain(npar, P):
        S['danger'] += 1; ex.append(('gx', st[0], h, v))
    for v in nchg:
      if v in nwl:
        kd, _ = want(m, npar, nchg, v)
        if kd == 'down': S['viol'] += 1
  r = m.explore(visit_trans=trans, cap=cap)
  if r == 'CAP': S['cap'] += 1
  return S, ex
def score(S): return S['deep'] + 50 * S['danger'] + 10000 * S['viol']
def mutate(E, n, rng):
  E = set(E); u, v = rng.randint(1, n), rng.randint(2, n)
  if u == v or (u, v) == (1, 2): return E
  if (u, v) in E: E.discard((u, v))
  else: E.add((u, v))
  return E
if __name__ == '__main__':
  rng = random.Random(int(sys.argv[1])); steps = int(sys.argv[2]); grow = int(os.environ.get('GROW', 2))
  n = 11 + grow; E = {(p, a) for a, ps in HAND11.items() for p in ps} | {(1, 2)}
  for v in range(12, n + 1):
    for p in rng.sample(range(2, v), 2): E.add((p, v))
  cur = evaluate(E, n); best = score(cur[0]) if cur else -1; tot = collections.Counter()
  for it in range(steps):
    E2 = mutate(E, n, rng)
    for _ in range(rng.randint(0, 2)): E2 = mutate(E2, n, rng)
    r = evaluate(E2, n)
    if r is None: continue
    S, ex = r; sc = score(S); tot['eval'] += 1
    if S['danger'] or S['viol']:
      tot['danger_inst'] += 1
      print('DANGER', dict(S), sorted(E2), ex[:2], flush=True)
    if sc >= best: E, best = E2, sc
    if it % 50 == 49: print(it + 1, 'best', best, dict(tot), flush=True)
  print('final', best, sorted(E))
