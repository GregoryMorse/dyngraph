# TREE-MEET along random (and adversarial) pop orders on instances too large for ub_meet.py.
# Per act: UPMOVE (resolved moves go to a strict ancestor), SHRINK (no resolved chain grows), and per run:
# terminal correctness, acts <= |Aff|*|Sub z|, and the act count of the unpatched rule (ub_model.M) for contrast.
# Usage: python -I ub_meet_sim.py sim N seed | ctr | climb FILE      (env ADV=1: adversarial pop policy)
import sys, pathlib, ast, os
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections
from ub_model import M
from ub_meet import MM
from tree_mc import instance_from_edges
C = collections.Counter(); EX = {}
ADV = os.environ.get('ADV') == '1'
def pick(m, st, rng):
  wl = sorted(st[2])
  if not ADV: return rng.choice(wl)
  # adversarial: prefer a pop that acts with the deepest target (most work later), random tie-break
  best, bw = None, []
  for w in wl:
    nt, info = m.step(st, w)
    sc = -1 if info is None else len(m.chain(dict(nt[0]), w))
    if best is None or sc > best: best, bw = sc, [w]
    elif sc == best: bw.append(w)
  return rng.choice(bw)
def run(m, rng, check):
  st = m.init(); acts = 0; cap = 50 * len(m.Al) * len(m.nodes); per = collections.Counter()
  while st[2] and acts < cap:
    w = pick(m, st, rng); par, chg = dict(st[0]), st[1]
    nt, info = m.step(st, w)
    if info is not None:
      acts += 1; per[w] += 1
      if check:
        npar = dict(nt[0]); first, moved, old, t = info
        if moved and not first and t not in m.chain(par, old)[1:]: C['UPMOVE_fail'] += 1; EX.setdefault('UP', (st, w))
        for a in chg:
          if not set(m.chain(npar, a)) <= set(m.chain(par, a)): C['SHRINK_fail'] += 1; EX.setdefault('SH', (st, w, a))
    st = nt
  p = dict(st[0])
  ok = not st[2] and set(st[1]) == set(m.Al) and all(p[a] == m.true[a] for a in m.Al)
  return acts, ok, max(per.values(), default=0)
def go(I, tag, rng, R):
  mm, mo = MM(I), M(I)
  z = I['z']; subz = sum(1 for v in mm.nodes if z in mm.chain(dict(mm.init()[0]), v)); bound = len(mm.Al) * subz
  for _ in range(R):
    a1, ok1, pv = run(mm, rng, True); a0, ok0, _ = run(mo, rng, False)
    C['runs'] += 1; C['acts_meet'] += a1; C['acts_unpatched'] += a0
    C['max_vertex_acts_meet'] = max(C['max_vertex_acts_meet'], pv)
    if not ok1: C['WRONG_meet'] += 1; EX.setdefault('WRONG', tag)
    if not ok0: C['WRONG_unpatched'] += 1
    if a1 > bound: C['BOUND_fail'] += 1; EX.setdefault('BOUND', (tag, a1, bound))
    C['max_acts_over_bound_x100'] = max(C['max_acts_over_bound_x100'], 100 * a1 // bound)
if __name__ == '__main__':
  rng = random.Random(11); src = sys.argv[1]
  if src == 'ctr':
    from ub_ctr1 import inst, PRED
    P2 = dict(PRED); P2[11] = [2, 5, 9]
    for p, tag in ((PRED, 'ctr1'), (P2, 'ctr2')): go(inst(p), tag, rng, 5000)
  elif src == 'climb':
    seen = set()
    for line in open(sys.argv[2]):
      if not line.startswith('DANGER'): continue
      E = ast.literal_eval(line[line.index('['):line.index(']') + 1])
      if tuple(E) in seen: continue
      seen.add(tuple(E)); n = max(max(e) for e in E)
      I = instance_from_edges(list(range(1, n + 1)), sorted(set(E) | {(1, 2)}), 1, 1, 2)
      if I: go(I, ('climb', len(seen)), rng, 300)
  else:
    from ub_sim import graphs
    for I, tag in graphs(int(sys.argv[2]), int(sys.argv[3])): go(I, tag, rng, 10)
  print(dict(C)); print({k: str(v)[:600] for k, v in EX.items()})
