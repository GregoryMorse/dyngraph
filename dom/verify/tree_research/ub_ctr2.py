# Variant of ub_ctr1 with v = 11's images gathered deeper (preds {5, 9}): does kappa strictly INCREASE?
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M
import ub_beta, ub_laws, ub_cyc
from ub_ctr1 import inst, PRED
P2 = dict(PRED); P2[11] = [2, 5, 9]
m = M(inst(P2))
ub_beta.run(m, 'ctr2', cap=400000); print(dict(ub_beta.C)); print({k: str(v)[:400] for k, v in ub_beta.EX.items()})
_g = ub_cyc.graph; ub_laws.graph = lambda m, cap=60000: _g(m, cap=400000)
ub_laws.law(m, 'ctr2'); print(dict(ub_laws.C)); print({k: str(v)[:400] for k, v in ub_laws.EX.items() if k != 'V'})
