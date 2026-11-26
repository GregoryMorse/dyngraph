# Print an instance (preds, old tree, true tree, A, blocks) and a shortest pop path to a given state.
import sys, pathlib, collections
_HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2])); sys.path.insert(0, str(_HERE))
from ub_model import M, instances
def show(m):
  print('A', m.Al, 'z', m.I['z'])
  print('old', {v: m.old[v] for v in m.nodes if m.old.get(v) is not None})
  print('true', {v: m.true[v] for v in m.nodes if m.true.get(v) is not None})
  print('preds', {v: sorted(p for p in m.pred[v] if p in m.old or p == m.r) for v in m.nodes if v != m.r})
  print('blocks', {a: sorted(u for u in m.nodes if m.block.get(u) == a) for a in m.Al})
def path_to(m, target_par, cap=200000):
  i0 = m.init(); prev = {i0: None}; q = collections.deque([i0])
  while q:
    st = q.popleft()
    if st[0] == target_par: break
    for w in sorted(st[2]):
      nt, info = m.step(st, w)
      if nt not in prev: prev[nt] = (st, w, info); q.append(nt)
    if len(prev) > cap: return None
  path = []; s = st
  while prev[s] is not None:
    ps, pw, pi = prev[s]; path.append((pw, pi)); s = ps
  return list(reversed(path)), st
if __name__ == '__main__':
  kind, idx = sys.argv[1], int(sys.argv[2])
  I = list(instances(kind, 300, 7, 0 if kind == 'rnd' else 5))[idx]
  m = M(I); show(m)
  tgt = tuple(eval(sys.argv[3]))
  r = path_to(m, tgt)
  if r:
    for pw, pi in r[0]: print('  pop', pw, '->', pi)
    print('  state', r[1][0], 'chg', sorted(r[1][1]), 'wl', sorted(r[1][2]))
