# HIST-UP: at every repeat move of w, the new target t was an ancestor of par w (strict) in the tree just
# after w's previous act, i.e. t in chain_tau(par w) where tau = w's last act.  HIST-UP implies TreeNET
# (beta_now(t) <= beta_tau(t) < beta_tau(par w) = kappa(w) - 1).  Exhaustive over all pop orders, with the
# ghost H[w] = chain of w right after its last act (ub_model.step keeps it in st[3]).
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections, random
from ub_model import M, instances
from ub_laws import gen, hand11
C = collections.Counter(); EX = {}
def run(m, tag, cap=60000):
  def trans(st, w, nt, info):
    if info is None or info[0] or not info[1]: return
    H = dict(st[3]); t = info[3]
    C['rep'] += 1
    if t not in H[w]: C['HISTUP_fail'] += 1; EX.setdefault('HU', (tag, st[0], sorted(st[1]), w, info, sorted(H[w])))
  r = m.explore(visit_trans=trans, cap=cap)
  C['inst'] += 1
  if r == 'CAP': C['cap'] += 1
def sim(m, tag, rng, runs):
  for r in range(runs):
    st = m.init(); n = 0
    while st[2] and n < 800:
      n += 1; w = rng.choice(sorted(st[2])); nt, info = m.step(st, w)
      if info is not None and not info[0] and info[1]:
        C['rep'] += 1
        if info[3] not in dict(st[3])[w]: C['HISTUP_fail'] += 1; EX.setdefault('HU', (tag, st[0], w, info))
      st = nt
if __name__ == '__main__':
  if sys.argv[1] == 'hand11': run(M(hand11()), 'hand11')
  elif sys.argv[1] == 'families':
    for kind in ('motif', 'rnd', 'hub'):
      for i, I in enumerate(instances(kind, 300, 7, 0 if kind == 'rnd' else 5)): run(M(I), (kind, i))
  elif sys.argv[1] == 'flat':
    from ub_flat import flat
    for I, tag in flat(int(sys.argv[2]), int(sys.argv[3])): run(M(I), tag)
  elif sys.argv[1] == 'sim':
    from ub_sim import graphs
    rng = random.Random(int(sys.argv[3]))
    for I, tag in graphs(int(sys.argv[2]), int(sys.argv[3])): sim(M(I), tag, rng, int(sys.argv[4]))
  else:
    for j, (I, tag) in enumerate(gen(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))): run(M(I), tag)
  print(dict(C)); print({k: str(v)[:800] for k, v in EX.items()})
