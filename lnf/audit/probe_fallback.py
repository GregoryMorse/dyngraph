"""Certified recomputation fallback (paper thm:fallback), implemented and
exercised.

The fallback variant executes the proved non-adopting routines on every
DFS-preserving update and, on every tree-restructuring update (a
tree-adopting insertion or a tree-edge deletion), discards the repair pass
entirely and recomputes the maintained state from Definition def:collapse
(the offline construction) on the maintained jungle.  Its unconditional
correctness consumes no repair-pass theorem; the optimized repair is a fast
path whose agreement with the fallback is the content of the repair-pass
theorem chain.

This driver replays reachable-model sequences twice -- once through the
optimized pipeline, once through the fallback variant -- and checks, after
EVERY operation:
  (1) both variants against the offline oracle (per-operation exactness of
      the fallback, and of the optimized path it must agree with), and
  (2) the two variants against each other (state equality: counts, headers,
      types, records), the machine form of the fast-path/fallback agreement.
Wall-clock totals for the restructuring operations are reported for both
variants.  Exit is nonzero on any failure.
"""
import os, random, sys, time
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import dfs
import lnf_verify as v
from lnf_all import new_algo_loops

def _install(l, base):
  l[0][:] = base[0]
  l[1].clear(); l[1].update(base[1])
  l[2].clear(); l[2].update(base[2])
  l[3].clear(); l[3].update({h: {e: set(ws) for e, ws in recs.items()}
                             for h, recs in base[3].items()})

def _fb_add(succ, pred, d, l, a, b, stats):
  for n in (a, b):
    if n not in succ:
      succ[n] = set(); pred[n] = set()
      dfs.add_node_dfs(d[0], d[1], d[2], n)
      v.add_node_lnf(n, l[1], l[2])
  succ[a].add(b); pred[b].add(a)
  pre_parent = d[0].pred.get(b)
  dfs.do_inc_add_edge_dfs(succ, d[0], d[1], d[2], a, b)
  if d[0].pred.get(b) == a and pre_parent != a:
    # tree-adopting insertion: recompute from the construction on the
    # maintained jungle (thm:fallback), skipping the repair pass entirely
    t0 = time.perf_counter()
    _install(l, v.adapt_offline_havlak(new_algo_loops(succ, d[1])))
    stats["fb_restruct"] += 1; stats["fb_time"] += time.perf_counter() - t0
  else:
    v.inc_havlak_lnf(a, b, succ, pred, d[0], d[1], l[0], l[1], l[2], l[3])

def _fb_rem(root, succ, pred, d, l, a, b, stats):
  succ[a].remove(b); pred[b].remove(a)
  cur_edge = dfs.do_classify_edge(d[0], d[1], a, b)
  dfs.do_dec_remove_edge_dfs(succ, pred, d[0], d[1], d[2], a, b)
  if cur_edge == dfs.TREE_EDGE:
    t0 = time.perf_counter()
    _install(l, v.adapt_offline_havlak(new_algo_loops(succ, d[1])))
    stats["fb_restruct"] += 1; stats["fb_time"] += time.perf_counter() - t0
  else:
    v.dec_havlak_lnf(a, b, cur_edge == dfs.FORWARD_EDGE, succ, pred,
                     d[0], d[1], l[0], l[1], l[2], l[3], cur_edge=cur_edge)
  for n in (a, b):
    if n != root and n in succ and len(pred[n]) == 0 and len(succ[n]) == 0:
      del succ[n]; del pred[n]
      dfs.remove_node_dfs(d[0], d[1], d[2], n)
      v.remove_node_lnf(n, l[1], l[2])

def _opt_add(succ, pred, d, l, a, b, stats):
  pre_parent = d[0].pred.get(b) if b in succ else None
  t0 = time.perf_counter()
  v._lnf_seq_add(succ, pred, d, l, a, b)
  if d[0].pred.get(b) == a and pre_parent != a:
    stats["opt_restruct"] += 1; stats["opt_time"] += time.perf_counter() - t0

def _opt_rem(root, succ, pred, d, l, a, b, stats):
  cur_edge = dfs.do_classify_edge(d[0], d[1], a, b)
  t0 = time.perf_counter()
  v._lnf_seq_rem(root, succ, pred, d, l, a, b)
  if cur_edge == dfs.TREE_EDGE:
    stats["opt_restruct"] += 1; stats["opt_time"] += time.perf_counter() - t0

def _agree(op, lo, lf):
  a = (list(lo[0]), lo[1], lo[2], lo[3])
  b = (list(lf[0]), lf[1], lf[2], lf[3])
  if a != b:
    raise SystemExit("FAST PATH / FALLBACK DISAGREE %s:\n opt=%s\n fb=%s"
                     % (op, a, b))

def run_sequences(iterations, nodes, nedges, seed, stats):
  root = 1
  rng = random.Random(seed)
  for it in range(iterations):
    adds = v.random_reachable_adds(root, nodes, nedges, rng)
    rems = v.random_reachable_removal_order(root, adds, rng)
    so, po, do_, lo = v._lnf_seq_state(root)
    sf, pf, df, lf = v._lnf_seq_state(root)
    for a, b in adds:
      _opt_add(so, po, do_, lo, a, b, stats)
      v._lnf_seq_check(("opt add", a, b, it), root, so, po, do_, lo)
      _fb_add(sf, pf, df, lf, a, b, stats)
      v._lnf_seq_check(("fb add", a, b, it), root, sf, pf, df, lf)
      _agree(("add", a, b, it), lo, lf)
      stats["ops"] += 1
    for a, b in rems:
      _opt_rem(root, so, po, do_, lo, a, b, stats)
      v._lnf_seq_check(("opt rem", a, b, it), root, so, po, do_, lo)
      _fb_rem(root, sf, pf, df, lf, a, b, stats)
      v._lnf_seq_check(("fb rem", a, b, it), root, sf, pf, df, lf)
      _agree(("rem", a, b, it), lo, lf)
      stats["ops"] += 1

def main(big=False):
  stats = {"ops": 0, "fb_restruct": 0, "fb_time": 0.0,
           "opt_restruct": 0, "opt_time": 0.0}
  run_sequences(200 if big else 60, 10, 20, 7, stats)
  run_sequences(60 if big else 20, 14, 30, 8, stats)
  print("fallback driver: %d ops replayed through BOTH variants, every state "
        "oracle-checked per operation, variants state-equal throughout; "
        "%d restructuring ops recomputed by the fallback (%.3fs) vs %d by "
        "the optimized repair (%.3fs)"
        % (stats["ops"], stats["fb_restruct"], stats["fb_time"],
           stats["opt_restruct"], stats["opt_time"]))
  print("probe_fallback: ALL OK")

if __name__ == "__main__":
  main("--big" in sys.argv)
