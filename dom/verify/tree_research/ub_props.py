# History-free properties of a phase-2-style tree state (par over A, chg = resolved set).
import sys, pathlib
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M
def props(m, par, chg, which):
  ch = {}
  for u in m.nodes:
    c = m.chain(par, u)
    if c is None: return None
    ch[u] = c
  res = [a for a in m.Al if a in chg]
  valid = {v for v in m.nodes if all((x not in m.A) or (x in chg) for x in ch[v])}
  T = {a: m.tgt(par, chg, a) for a in res}
  sub = {u: {v for v in m.nodes if u in ch[v]} for u in m.nodes}
  out = {}
  if 'IQ' in which or 'IQI' in which:
    pass
  if 'IQ' in which:
    ok = True
    for y in res:
      for v in res:
        if v != y and v in sub[y] and not any(d in sub[y] for d in m.D(par, chg, v)) and T[v] not in ch[T[y]]: ok = False
    out['IQ'] = ok
  if 'IQI' in which:
    ok = True
    for y in res:
      for v in res:
        if v != y and v in sub[y] and any(b != v and b in res and v in ch[b] for b in m.Al) and not any(d in sub[y] for d in m.D(par, chg, v)) and T[v] not in ch[T[y]]: ok = False
    out['IQI'] = ok
  if 'PA' in which:
    out['PA'] = all(d == par[a] for a in res for d in m.D(par, chg, a) if d in ch[par[a]])
  if 'K3' in which:
    out['K3'] = all(m.tdom[v] <= set(ch[v]) for v in valid)
  if 'DS' in which:
    ok = True
    for w in valid:
      for x in sub[w]:
        if x in valid and not (m.tdom[x] - sub[w]) <= m.tdom[w]: ok = False; break
      if not ok: break
    out['DS'] = ok
  if 'NC' in which:
    out['NC'] = all(T[a] is not None and a not in ch[T[a]] for a in res)
  red = {a for a in res if T[a] is not None and set(ch[T[a]]) <= set(ch[a])}
  if 'RED' in which:
    out['RED'] = all(a in red for a in res)
  if 'R1' in which:
    out['R1'] = all(u in red for u in res if any(b != u and b in res and u in ch[b] for b in m.Al))
  if 'ND' in which:
    out['ND'] = all(not (T[a] != par[a] and par[a] in ch[T[a]]) for a in res)
  if 'STAT' in which:
    out['STAT'] = all(par[a] in ch[d] for a in res for d in m.D(par, chg, a) if d not in m.block)
  if 'FORK' in which or 'FORK2' in which:
    ok = True
    for w in res:
      if w in red: continue
      X = sub[w]
      fork = m.lca(par, par[w], T[w])
      for a in res:
        if a == w: continue
        Da = m.D(par, chg, a)
        if not any(d in X for d in Da): continue
        Dout = [d for d in Da if d not in X]
        if not Dout:
          if w not in red: ok = False; break
        else:
          lo = Dout[0]
          for d in Dout[1:]: lo = m.lca(par, lo, d)
          if ('FORK2' in which and m.lca(par, lo, T[w]) not in ch[par[w]]) or ('FORK2' not in which and lo not in ch[fork]): ok = False; break
      if not ok: break
    out['FORK2' if 'FORK2' in which else 'FORK'] = ok
  return out
