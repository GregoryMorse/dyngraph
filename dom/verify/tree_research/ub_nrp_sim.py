# NO-REPEAT-PARENT and per-vertex act counts along random pop orders (cheap: per-run history only).
# Sources: ctr (hand counterexamples to TreeNET), climb FILE (DANGER lines of ub_climb.py), sim N seed.
import sys, pathlib, ast
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import random, collections
from ub_model import M
from tree_mc import instance_from_edges
C = collections.Counter(); EX = {}
def runs(m, tag, rng, R, adv=False):
  mn = len(m.Al) * len(m.nodes)
  for r in range(R):
    st = m.init(); hist = collections.defaultdict(list); acts = 0
    while st[2] and acts < 4 * mn:
      w = rng.choice(sorted(st[2])); par = dict(st[0])
      nt, info = m.step(st, w)
      if info is not None:
        acts += 1; t = info[3]
        if t in hist[w]: C['REPEAT'] += 1; EX.setdefault('REP', (tag, st[0], w, info, hist[w]))
        hist[w].append(t)
      st = nt
    C['runs'] += 1; C['acts'] += acts
    C['max_vertex_acts'] = max(C['max_vertex_acts'], max(len(h) for h in hist.values()))
    C['max_acts_over_mn_x100'] = max(C['max_acts_over_mn_x100'], acts * 100 // mn)
    if st[2]: C['RUNAWAY'] += 1
def edges_inst(E):
  n = max(max(e) for e in E)
  return instance_from_edges(list(range(1, n + 1)), sorted(set(E) | {(1, 2)}), 1, 1, 2)
if __name__ == '__main__':
  rng = random.Random(5); src = sys.argv[1]
  if src == 'ctr':
    from ub_ctr1 import inst, PRED
    P2 = dict(PRED); P2[11] = [2, 5, 9]
    for p, tag in ((PRED, 'ctr1'), (P2, 'ctr2')): runs(M(inst(p)), tag, rng, 20000)
  elif src == 'climb':
    seen = set()
    for line in open(sys.argv[2]):
      if not line.startswith('DANGER'): continue
      E = ast.literal_eval(line[line.index('['):line.index(']') + 1])
      if tuple(E) in seen: continue
      seen.add(tuple(E)); I = edges_inst(E)
      if I: runs(M(I), 'climb', rng, 3000)
  else:
    from ub_sim import graphs
    for I, tag in graphs(int(sys.argv[2]), int(sys.argv[3])): runs(M(I), tag, rng, 20)
  print(dict(C)); print({k: str(v)[:700] for k, v in EX.items()})
