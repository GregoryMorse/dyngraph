# Reference implementation of SGL-TREE-MEET (the 2026-11-11 repair of METHOD_TREE_SGL; ERRATA B).
#
# The only change from dominators.py lines 221-249: when a RESOLVED w is popped, its candidate domTemp
# (lca of the visible predecessor images) is met with its current parent,
#     domTemp := lca(domTemp, pred[w]),
# so every move goes to a strict ancestor of the current parent.  First resolutions are unchanged.
# The monitor/re-add rule, the final J-edge update and everything else are copied verbatim.
#
# dominators.py is read-only for dom/ work; this file is the executable statement of the repaired
# algorithm, and `install()` swaps it in for METHOD_TREE_SGL (monkeypatch, used by the tests below).
#
# Usage (from dom/):  python -I tools/tree_meet.py ITERS NODES SEED [ops]
#   runs random insert/delete sequences, checks every update against Lengauer-Tarjan (check_dom),
#   asserts the proved invariants on every act, and reports work counters for MEET vs the original.
import sys, pathlib, random, collections
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
import dominators as D
import graph

STATS = collections.Counter()
CHECK = True          # assert UPMOVE / BOUND on every call (costly; the test driver turns it on)
MEET = True           # False = the original METHOD_TREE_SGL rule (for work comparisons only)

def tree_meet_loop(succ, pred, dom_tree, jsucc, domAffected, z):
  changes = {x for x in domAffected}
  pseudoAffected, monitor, changed = {}, {}, set()
  def calcDoms(x, pseudoDom):
    nextPseudo = x if x in domAffected else pseudoDom
    for y in dom_tree.succ[x]: calcDoms(y, nextPseudo)
    if not pseudoDom is None: pseudoAffected[x] = pseudoDom
  calcDoms(z, None)
  for w in domAffected:
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      q = p if not p in pseudoAffected else pseudoAffected[p]
      if q != w and q in domAffected:
        if not q in monitor: monitor[q] = set()
        monitor[q].add(w)
  olddom = {x: dom_tree.pred[x] for x in domAffected}
  subz = len(dom_tree.subTree(z)) if CHECK else 0
  acts = collections.Counter()
  while len(changes) != 0:
    w, domTemp = changes.pop(), None
    STATS['pops'] += 1
    for p in pred[w]:
      if not p in dom_tree.pred: continue
      d = p if not p in pseudoAffected or pseudoAffected[p] in changed else pseudoAffected[p]
      if d in domAffected and not d in changed: continue
      if domTemp is None: domTemp = d
      else: domTemp = dom_tree.lca(domTemp, d)
      STATS['lca'] += 1
    if MEET and not domTemp is None and w in changed and domTemp != dom_tree.pred[w]:
      t0 = domTemp
      domTemp = dom_tree.lca(domTemp, dom_tree.pred[w])          # THE MEET (only change)
      STATS['lca'] += 1
      if domTemp != t0: STATS['meet_fired'] += 1                # a side/down want was cut to the lca
    if not domTemp is None and (domTemp != dom_tree.pred[w] or not w in changed):
      if CHECK and MEET and w in changed:   # UPMOVE: strict ancestor of the current parent
        assert dom_tree.isAncestor(dom_tree.pred[w], domTemp) and domTemp != dom_tree.pred[w], 'UPMOVE'
      changed.add(w); acts[w] += 1; STATS['acts'] += 1
      moved = domTemp != dom_tree.pred[w]
      if moved: dom_tree.remove_edge(dom_tree.pred[w], w); dom_tree.add_edge(domTemp, w); STATS['moves'] += 1
      for zz in (domAffected if moved else (w,)):
        if not dom_tree.isAncestor(zz, w): continue
        if zz in monitor:
          changes |= {x for x in monitor[zz] if not x in changed or not dom_tree.lca(dom_tree.pred[x], zz) in {zz, dom_tree.pred[x]}}
    elif not domTemp is None: assert domTemp == dom_tree.pred[w]
  if CHECK and MEET:
    assert sum(acts.values()) <= len(domAffected) * subz, 'BOUND'
    STATS['max_vertex_acts'] = max(STATS['max_vertex_acts'], max(acts.values(), default=0))
    STATS['max_acts_per_A_subz_x100'] = max(STATS['max_acts_per_A_subz_x100'],
                                              100 * sum(acts.values()) // max(1, len(domAffected) * subz))
  for w in domAffected:
    if olddom[w] != dom_tree.pred[w]:
      if w in succ[olddom[w]]: jsucc[olddom[w]].add(w)
      if w in jsucc[dom_tree.pred[w]]: jsucc[dom_tree.pred[w]].remove(w)

_orig_do = D.do_dec_dom_sreedhar_gao_lee
def do_dec_meet(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, loopentries, x, y, method=D.METHOD_LNF):
  if method != D.METHOD_TREE_SGL:
    return _orig_do(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, loopentries, x, y, method)
  if not x is None and x != dom_tree.pred[y]: jsucc[x].remove(y)          # lines 171-175 verbatim
  if x == y: return
  z = dom_tree.pred[y]
  if z is None: return
  domAffected = {w for w in {y} | D.compute_idf(dom_tree, jsucc, [y]) if dom_tree.level[w] == dom_tree.level[y]}
  tree_meet_loop(succ, pred, dom_tree, jsucc, domAffected, z)
def install(): D.do_dec_dom_sreedhar_gao_lee = do_dec_meet
def uninstall(): D.do_dec_dom_sreedhar_gao_lee = _orig_do

def run(iters, nodes, seed, ops):
  install()
  for it in range(iters):
    random.seed(seed * 1000003 + it); rng = random.Random(seed * 7919 + it)
    edges = graph.random_digraph(nodes, False)
    succ, pred = {1: set()}, {1: set()}
    dom_tree, jsucc = D.init_dom(1)
    def add(a, b):
      for v in (a, b):
        if not v in succ: succ[v] = set(); pred[v] = set()
      if b in succ[a]: return
      succ[a].add(b); pred[b].add(a)
      D.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, a, b)
    for a, b in edges: add(a, b)
    D.check_dom(1, succ, dom_tree, jsucc)
    live = [e for e in edges]
    for _ in range(ops):
      if live and rng.random() < 0.7:
        a, b = live.pop(rng.randrange(len(live)))
        if not b in succ[a]: continue
        succ[a].remove(b); pred[b].remove(a)
        D.dec_dom_sreedhar_gao_lee(succ, pred, dom_tree, jsucc, None, None, None, a, b, D.METHOD_TREE_SGL)
        STATS['dels'] += 1
      else:
        vs = sorted(succ); a, b = rng.choice(vs), rng.choice(vs)
        if a == b or b == 1: continue
        add(a, b); live.append((a, b)); STATS['ins'] += 1
      D.check_dom(1, succ, dom_tree, jsucc)
      STATS['checked'] += 1
  uninstall()

if __name__ == '__main__':
  sys.setrecursionlimit(100000)
  iters, nodes, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
  ops = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
  for MEET in (True, False):
    STATS.clear(); run(iters, nodes, seed, ops)
    print('MEET' if MEET else 'ORIG', dict(STATS), flush=True)
