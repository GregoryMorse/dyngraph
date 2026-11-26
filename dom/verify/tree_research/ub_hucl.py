# Closed form of HIST-UP* on reachable states (ghost G[v] = union of chain(par v) since v's last act):
#   HU  : t(v) in G[v] or t(v) in Sub(par v)                      (for every resolved v)
#   HUCL: chain(t(v)) subset of G[v] or t(v) in Sub(par v)
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
import collections
from ub_model import M
import ub_hu
from ub_laws import want
C = ub_hu.C; EX = ub_hu.EX
def extra(m, s, G):
  par, chg = dict(s[0]), s[1]
  for v in chg:
    t = m.tgt(par, chg, v)
    if t is None: continue
    if par[v] in m.chain(par, t): continue        # t in Sub(par v)
    C['pre'] += 1
    if t not in G[v]: C['HU_state_fail'] += 1; EX.setdefault('HUs', (s[0], sorted(chg), v, t, sorted(G[v])))
    if not set(m.chain(par, t)) <= G[v]: C['HUCL_fail'] += 1; EX.setdefault('HUCL', (s[0], sorted(chg), sorted(s[2]), v, t, sorted(G[v])))
if __name__ == '__main__':
  for I, tag in ub_hu.source(sys.argv): ub_hu.explore(M(I), tag, extra=extra)
  print(dict(C)); print({k: str(v)[:800] for k, v in EX.items()})
