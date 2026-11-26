import sys, random, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
import dominators as D
import graph

STATS = collections.Counter()
orig_do = D.do_dec_dom_sreedhar_gao_lee
CTX = {}

def treeset(dt):
  return {a: dt.pred[a] for a in dt.pred if dt.pred[a] is not None}

def dom_of(succ_edges, nodes):
  s = {v: set() for v in nodes}
  for a, b in succ_edges: s[a].add(b)
  t = D.tarjan_doms(1, s)
  return {a: t.pred[a] for a in t.pred if t.pred[a] is not None}

def patched_dec(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, loopentries, x, y, method=D.METHOD_LNF):
  # replicates dec_dom_sreedhar_gao_lee detach branch with instrumentation
  if not x in dom_tree.pred: return
  if dom_tree.pred[y] == x and all(not z in dom_tree.pred or dom_tree.isAncestor(z, y) for z in pred[y]):
    R = set(dom_tree.bfsSubTree(y))
    jtargets = set()
    for z in reversed(dom_tree.bfsSubTree(y)):
      dom_tree.remove_edge(dom_tree.pred[z], z); dom_tree.remove_node(z)
      jtargets |= jsucc[z]
      del jsucc[z]
    targets = [t for t in jtargets if t in dom_tree.pred]
    STATS['detach'] += 1
    STATS['ntargets_%d' % min(len(targets), 4)] += 1
    # H_i = graph with R present (via x->y kept) minus edges R->t_j, j<=i  (current succ has (x,y) removed; add back)
    base = {a: set(b) for a, b in succ.items()}
    base[x].add(y)
    nodes = list(base.keys())
    done = []
    P = set()
    for t in targets:
      # state BEFORE call i: compare
      Hi = {(a, b) for a in base for b in base[a] if not (a in R and b in P)}
      domHi = dom_of(Hi, nodes)
      cur = treeset(dom_tree)
      sub = {k: v for k, v in domHi.items() if k not in R}
      STATS['pre_equal_HI' if cur == sub else 'pre_NOT_equal_HI'] += 1
      if cur != sub and STATS['shown'] < 2:
        STATS['shown'] += 1
        print('R', sorted(R), 'targets', targets, 'done', done, 't', t)
        print('succ', {a: sorted(b) for a, b in succ.items()})
        print('stale', cur); print('H_i  ', sub)
        W = {(a, b) for a in base for b in base[a] if not (a in R)}
        print('W    ', {k: v for k, v in dom_of(W, nodes).items() if k not in R})
      if t in dom_tree.pred and dom_tree.pred[t] is not None:
        P |= {w for w in {t} | D.compute_idf(dom_tree, jsucc, [t]) if dom_tree.level[w] == dom_tree.level[t]}
      orig_do(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, loopentries, None, t, method)
      done.append(t)
      Hn = {(a, b) for a in base for b in base[a] if not (a in R and b in P)}
      domHn = dom_of(Hn, nodes)
      cur = treeset(dom_tree)
      sub = {k: v for k, v in domHn.items() if k not in R}
      STATS['post_equal_Hnext' if cur == sub else 'post_NOT_equal_Hnext'] += 1
  else:
    orig_do(succ, pred, dom_tree, jsucc, dfs_tree, dfs_int, loopentries, x, y, method)

D.dec_dom_sreedhar_gao_lee_orig = D.dec_dom_sreedhar_gao_lee
def run(iters, nodes, seed, method):
  random.seed(seed)
  for it in range(iters):
    edges = graph.random_digraph(nodes, False)
    succ, pred = {1: set()}, {1: set()}
    dom_tree, jsucc = D.init_dom(1)
    for a, b in edges:
      for v in (a, b):
        if not v in succ: succ[v] = set(); pred[v] = set()
      succ[a].add(b); pred[b].add(a)
      D.inc_dom_sreedhar_gao_lee(succ, dom_tree, jsucc, a, b)
    while edges:
      a, b = edges.pop()
      if not b in succ[a]: continue
      succ[a].remove(b); pred[b].remove(a)
      patched_dec(succ, pred, dom_tree, jsucc, None, None, None, a, b, method)
      D.check_dom(1, succ, dom_tree, jsucc)

if __name__ == '__main__':
  run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), [D.METHOD_TREE_SGL, D.METHOD_SGL, D.METHOD_SGL_ORIGINAL][int(sys.argv[4])])
  for k, v in sorted(STATS.items()): print(k, v)
