"""Real-CFG experiment for the reducible paper: replay IDA-exported CFGs
(cfgs/ corpus) through the dedicated reducible driver; verify against the offline
oracle; time local back-edge toggles vs full recomputation.

Entry-vertex caveat (reported, not hidden): the export lists the procedure's
entry block's out-edge first, so edges[0][0] is TAKEN AS the entry, but many
disassembly exports contain blocks unreachable from it (exception handlers,
jump-table fragments, tail-called stubs). The driver measures and reports the
reachable fraction per CFG and reports fully-reachable procedures separately
from multi-source disassembly graphs; both classes are verified (the
multi-source ones exercise exactly the virtual-root generality this paper
claims), but timing buckets are reported for each class."""
import sys, time, random, platform, statistics
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import graph, dfs
import lnf_verify as v
from lnf_offline import do_tarjan_loops

def _jungle_check(op, succ, pred, d, l):
  #per-op oracle relative to the maintained jungle (multi-source states arise
  #mid-replay when an edge's target precedes its source; fully supported now)
  base = v.adapt_offline_tarjan(do_tarjan_loops(pred, d[0], d[1], d[2]))
  cur = (list(l[0]), l[1], l[2])
  if not (list(base[0]) == cur[0] and base[1] == cur[1] and base[2] == cur[2]):
    raise ValueError("dynamic reducible LNF diverged from oracle", op, base, cur)

def replay_cfg(edges, per_op_oracle=False):
  nodes = {a for a, b in edges} | {b for a, b in edges}
  root = edges[0][0]
  #remap node ids FIRST (node 0 would collide with the DFS virtual root), then
  #initialize the driver state on the remapped root
  ids = {root: 1}
  for x in sorted(nodes):
    if x not in ids: ids[x] = len(ids) + 1
  edges = [(ids[a], ids[b]) for a, b in edges]
  root = 1
  succ, pred, d, l = v._red_seq_state(root)
  accepted, rejected = 0, 0
  for a, b in edges: #arbitrary order: multi-source insertion is fully general
    if v._red_seq_add(succ, pred, d, l, a, b): accepted += 1
    else: rejected += 1
    if per_op_oracle: _jungle_check(("add", a, b), succ, pred, d, l)
  _jungle_check(("final",), succ, pred, d, l)
  return root, succ, pred, d, l, accepted, rejected, 0

def back_edges(succ, d):
  out = []
  for a in succ:
    for b in succ[a]:
      if a != b and dfs.do_isBackEdge(d[0], d[1], a, b): out.append((a, b))
  return out

def reachable_fraction(edges):
  succ = {}
  for a, b in edges: succ.setdefault(a, set()).add(b)
  nodes = {a for a, b in edges} | {b for a, b in edges}
  root = edges[0][0]
  seen, st = {root}, [root]
  while st:
    u = st.pop()
    for w in succ.get(u, ()):
      if w not in seen: seen.add(w); st.append(w)
  return len(seen) / len(nodes)

def main(limit=40, seed=0, rounds=20):
  rng = random.Random(seed)
  cfgs = graph.get_real_cfgs(__import__("os").environ.get("CFG_DIR", __import__("os").path.join(_root, "cfgs")))
  cfgs = [e for e in cfgs if 20 <= len(e) <= 200]
  rng.shuffle(cfgs)
  cfgs = cfgs[:limit]
  print("environment: %s | Python %s | %s | %d repetitions per toggle" %
        (platform.platform(), platform.python_version(),
         platform.processor() or "unknown CPU", rounds))
  stats = {"cfgs": 0, "acc": 0, "rej": 0, "unreach": 0, "checked_per_op": 0,
           "fully_reachable": 0, "multi_source": 0}
  buckets = {}
  for edges in cfgs:
    n = len({a for a, b in edges} | {b for a, b in edges})
    rf = reachable_fraction(edges)
    cls = "reachable" if rf == 1.0 else "multi-source"
    stats["fully_reachable" if rf == 1.0 else "multi_source"] += 1
    try:
      root, succ, pred, d, l, acc, rej, unr = replay_cfg(edges, per_op_oracle=(n <= 40))
    except Exception as e:
      print("FAIL on cfg n=%d: %r" % (n, e)); raise
    print("cfg %d n=%d reach=%.0f%% (%s) done" % (stats["cfgs"], n, 100 * rf, cls), flush=True)
    stats["cfgs"] += 1; stats["acc"] += acc; stats["rej"] += rej; stats["unreach"] += unr
    if n <= 40: stats["checked_per_op"] += acc
    bes = back_edges(succ, d)
    if not bes: continue
    a, b = rng.choice(bes)
    tdyn_s, trec_s = [], []
    for _ in range(rounds):
      t0 = time.perf_counter()
      ok = v._red_seq_rem(root, succ, pred, d, l, a, b)
      assert ok #a back-edge removal never restructures the jungle, so never rejects
      ok = v._red_seq_add(succ, pred, d, l, a, b)
      assert ok
      tdyn_s.append((time.perf_counter() - t0) / 2)
    for _ in range(rounds):
      t0 = time.perf_counter()
      do_tarjan_loops(pred, *dfs.do_dfs([root], succ, d[1]))
      trec_s.append(time.perf_counter() - t0)
    key = "<50" if n < 50 else ("50-200" if n <= 200 else ">200")
    buckets.setdefault((cls, key), []).append(
        (n, statistics.mean(tdyn_s), statistics.mean(trec_s),
         statistics.stdev(tdyn_s), statistics.stdev(trec_s)))
  print("replayed %(cfgs)d CFGs (%(fully_reachable)d fully reachable from the export entry, "
        "%(multi_source)d multi-source disassembly graphs): %(acc)d accepted, "
        "%(rej)d rejected-irreducible, %(unreach)d unreachable-skipped; "
        "%(checked_per_op)d ops oracle-checked per-op" % stats)
  for cls in ("reachable", "multi-source"):
    for key in ("<50", "50-200", ">200"):
      rows = buckets.get((cls, key), [])
      if not rows: continue
      md = statistics.mean([r[1] for r in rows])
      mr = statistics.mean([r[2] for r in rows])
      sd = statistics.mean([r[3] for r in rows])
      sr = statistics.mean([r[4] for r in rows])
      print("bucket %s n%s: %d CFGs, mean n=%d | dynamic %.1f +- %.1f us/op | "
            "recompute %.1f +- %.1f us/op | ratio %.1fx" %
            (cls, key, len(rows), sum(r[0] for r in rows) / len(rows),
             1e6 * md, 1e6 * sd, 1e6 * mr, 1e6 * sr, mr / md))

if __name__ == "__main__":
  main()
