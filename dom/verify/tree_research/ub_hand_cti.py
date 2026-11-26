import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M
from ub_props import props
from tree_mc import instance_from_edges
# z=1, q=2, b=3, y=4, v=5, e=6, c=7 ; delete (1,5)
Gp = [(1,2),(1,3),(3,4),(2,4),(2,5),(7,5),(5,6),(3,7),(2,7),(6,2),(6,3),(2,6)]
E = Gp + [(1,5)]
I = instance_from_edges([1,2,3,4,5,6,7], sorted(E), 1, 1, 5)
m = M(I); print('A', m.Al, 'old', m.old, 'true', m.true)
par = {2:1, 3:1, 4:2, 5:4, 6:5, 7:2}; chg = frozenset(m.A)
W = ["K3","DS","NC","R1","ND","FORK2","STAT","PA"]
print('state props', props(m, par, chg, W))
p2 = dict(par); p2[4] = m.tgt(par, chg, 4); print('pop y ->', p2[4], props(m, p2, chg, W))
target = tuple(sorted(par.items()))
found = []
def vs(st):
  if st[0] == target and len(st[1]) == len(m.A): found.append(st)
print(m.explore(visit_state=vs, cap=2000000), 'reachable:', len(found), found[:1])
