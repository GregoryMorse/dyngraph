import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M
import ub_laws, ub_hu, ub_key
from ub_ctr1 import inst
from ub_cyc import graph
m = M(inst())
ub_hu.explore(m, 'ctr1', cap=400000); print('HU', dict(ub_hu.C), {k: str(v)[:400] for k, v in ub_hu.EX.items()})
ub_key.explore(m, 'ctr1', cap=400000); print('KEY', dict(ub_key.C), {k: str(v)[:400] for k, v in ub_key.EX.items()})
import ub_cyc
try:
  root, adj = graph(m, cap=400000)
  print('states', len(adj))
except Exception as e: print('graph fail', e)
