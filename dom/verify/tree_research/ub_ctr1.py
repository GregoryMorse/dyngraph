# Hand-built attempt at the gather-exit case (A) of TreeNET: P = 3, c1 = 4, t_g = 5, c2 = 6, g = 9, v = 11.
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M
from tree_mc import instance_from_edges
import ub_laws, ub_beta
PRED = {2: [3], 3: [1, 2], 4: [2, 3, 12], 5: [2, 4], 6: [2, 5, 7], 7: [2, 3], 8: [2, 5], 10: [2, 6, 8],
        13: [2, 6, 8], 9: [2, 10, 13], 11: [2, 4, 9], 12: [1, 2]}
def inst(pred=PRED):
  n = max(pred)
  E = sorted({(p, a) for a, ps in pred.items() for p in ps} | {(1, 2)})
  return instance_from_edges(list(range(1, n + 1)), E, 1, 1, 2)
if __name__ == '__main__':
  I = inst(); print('A', sorted(I['A']), 'z', I['z'], 'true', I['true'])
  m = M(I)
  # replay the intended pop order
  st = m.init()
  for w in [3, 4, 5, 7, 6, 8, 10, 13, 9, 11, 6, 10, 13, 9, 11, 12, 4, 11]:
    if w not in st[2]: print('  not listed', w); continue
    st, info = m.step(st, w); print('  pop', w, info, 'par', dict(st[0]))
  ub_laws.law(m, 'ctr1'); print(dict(ub_laws.C)); print({k: str(v)[:300] for k, v in ub_laws.EX.items() if k != 'V'})
  ub_beta.run(m, 'ctr1', cap=400000); print(dict(ub_beta.C)); print({k: str(v)[:300] for k, v in ub_beta.EX.items()})
