import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import ub_laws
from ub_model import M
from ub_ctr1 import inst
import ub_cyc
_g = ub_cyc.graph
ub_laws.graph = lambda m, cap=60000: _g(m, cap=400000)
m = M(inst()); ub_laws.law(m, 'ctr1')
print(dict(ub_laws.C)); print({k: str(v)[:500] for k, v in ub_laws.EX.items() if k != 'V'})
