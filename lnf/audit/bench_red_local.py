"""Local-edit benchmark for the reducible paper: nested-loop chain graph
(disjoint 8-vertex sibling loops under one outer loop n -> 1, plus one skip
edge enabling a reachability-preserving tree-edge toggle).

Unlike the first version of this benchmark (which toggled the single,
deliberately favorable constant-locality back edge 9 -> 2 regardless of n),
the edit distribution now SWEEPS locality: back-edge toggles at the start,
middle, and end of the graph (constant affected-body size 8 at varying
depths), a randomly chosen segment back edge, the OUTER back edge n -> 1
(affected body = the whole graph: the unfavorable extreme), and a tree-edge
toggle mid-graph (a genuine DFS restructuring including the snapshot cost;
its deletion keeps every vertex reachable via the skip edge, so it is always
accepted). Dynamic (DFS+LNF per op) vs offline recompute (do_dfs +
do_tarjan_loops); per-edit mean, standard deviation, and repetition counts
are reported, plus environment information."""
import os, sys, time, random, platform, statistics
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, __import__("os").path.join(_root, "lnf"))
import dfs
import lnf_verify as v
from lnf_offline import do_tarjan_loops

ROOT = 1

def build(n):
  succ, pred, d, l = v._red_seq_state(ROOT)
  edges = [(i, i + 1) for i in range(1, n)]
  seg_starts = list(range(2, n - 8, 8))
  edges += [(s + 7, s) for s in seg_starts]
  edges.append((n, 1))
  mid = seg_starts[len(seg_starts) // 2]
  edges.append((mid + 2, mid + 4))  # skip edge: tree toggle keeps reachability
  for a, b in edges:
    ok = v._red_seq_add(succ, pred, d, l, a, b)
    assert ok, (a, b)
  return succ, pred, d, l, seg_starts, mid

def edit_set(n, seg_starts, mid, rng):
  s0, s1, s2 = seg_starts[0], seg_starts[len(seg_starts) // 2], seg_starts[-1]
  sr = rng.choice(seg_starts)
  return [
    ("back-start (body 8)", (s0 + 7, s0)),
    ("back-middle (body 8)", (s1 + 7, s1)),
    ("back-end (body 8)", (s2 + 7, s2)),
    ("back-random (body 8)", (sr + 7, sr)),
    ("back-outer (body n)", (n, 1)),
    ("tree-restructure", (mid + 3, mid + 4)),
  ]

def run(n, rounds=100, seed=0):
  rng = random.Random(seed)
  succ, pred, d, l, seg_starts, mid = build(n)
  print("n=%d, %d repetitions per edit (one repetition = delete + re-insert):"
        % (n, rounds))
  trec_samples = []
  for _ in range(rounds):
    t0 = time.perf_counter()
    do_tarjan_loops(pred, *dfs.do_dfs([ROOT], succ, d[1]))
    trec_samples.append(time.perf_counter() - t0)
  mrec = statistics.mean(trec_samples)
  srec = statistics.stdev(trec_samples) if rounds > 1 else 0.0
  for name, (a, b) in edit_set(n, seg_starts, mid, rng):
    tdyn_samples = []
    for _ in range(rounds):
      t0 = time.perf_counter()
      ok = v._red_seq_rem(ROOT, succ, pred, d, l, a, b)
      assert ok, (name, a, b)
      ok = v._red_seq_add(succ, pred, d, l, a, b)
      assert ok, (name, a, b)
      tdyn_samples.append((time.perf_counter() - t0) / 2)
    md = statistics.mean(tdyn_samples)
    sd = statistics.stdev(tdyn_samples) if rounds > 1 else 0.0
    print("  %-22s dynamic %9.1f +- %7.1f us/op | recompute %9.1f +- %7.1f us/op | ratio %8.1fx"
          % (name, 1e6 * md, 1e6 * sd, 1e6 * mrec, 1e6 * srec, mrec / md))

if __name__ == "__main__":
  print("environment: %s | Python %s | %s" %
        (platform.platform(), platform.python_version(),
         platform.processor() or "unknown CPU"))
  for n in (100, 400, 1600, 6400):
    run(n)
