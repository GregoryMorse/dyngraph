"""Real-CFG experiment for the dynamic-dominators manuscript: replay the
FROZEN 80-procedure IDA-exported CFG sample (the same sha256-pinned manifest
the irreducible-LNF paper uses, lnf/audit/samples/irred_realcfg_sample.tsv)
through every dominator driver, then tear each CFG down with a seeded
reachability-preserving deletion of every edge -- the decremental regime on
real control-flow topology instead of synthetic workloads.

Per CFG: one shared operation trace (insertions in export order -- fully
general multi-source arrival -- followed by the randomized teardown), timed
per driver; CFGs with <= 40 vertices are additionally checked against the
offline oracle after EVERY operation, and every replay ends with the
end-of-run oracle.  The decremental-only ESA'19 driver joins on CFGs whose
built graph is reducible (reducibility is closed under deletion, so the
whole teardown stays in its class); DBS/DSNCA and the SGL family run
everywhere.  All three selfdomg-family drivers run explicitly (selfdomg-v
verified / selfdomg-u unverified / selfdomgx exact), and per-CFG raw
measurements are written to dom/data/dom_realcfg_results.csv with a mode
column.

CFG-selection rule (frozen; lnf/audit/samples/README.md): a seeded sampler
(seed 0) drew 80 procedure CFGs with 20-300 edges from the full six-binary
IDA-export corpus; the manifest pins each file by sha256 and the driver
refuses to run if any is missing -- no silent dependence on which corpus
files happen to be present.  The dominators review artifact ships the 80
sampled files themselves (all are tracked in the public repository; the
Windows-binary ones as sanitized topology-only copies), so this experiment
runs out of the box from the artifact root; set CFG_DIR to point at a full
corpus checkout otherwise."""
import os, sys, time, random, re, hashlib
_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.dirname(os.path.dirname(_HERE))
for _p in (_HERE, _ROOT):
  if _p not in sys.path: sys.path.insert(0, _p)
sys.path.append(os.path.join(_ROOT, "lnf"))
import dominators
import lnf_bench_compare as B
import lnf_bench_dommethods as M

SAMPLE_TSV = os.path.join(_ROOT, "lnf", "audit", "samples", "irred_realcfg_sample.tsv")
_EDGE_RES = (
  re.compile(r'^edge: { sourcename: "(\w+)" targetname: "(\w+)" label: "\w+" color: \w+ }\n$'),
  re.compile(r'^edge: { sourcename: "(\w+)" targetname: "(\w+)" }\n$'))

def _load_gdl(path):
  edges = []
  with open(path) as fp:
    for line in fp:
      for rx in _EDGE_RES:
        m = rx.match(line)
        if m: edges.append((int(m[1]), int(m[2]))); break
  return edges

def _sha256(path):
  with open(path, "rb") as fp:
    return hashlib.sha256(fp.read()).hexdigest()

def _flavor_alt(rel):
  lib, _, fname = rel.partition("/")
  alt = lib[:-len("_sanitized")] if lib.endswith("_sanitized") else lib + "_sanitized"
  return alt + "/" + fname

def load_frozen_sample(cfg_dir):
  if not os.path.exists(SAMPLE_TSV):
    raise SystemExit("frozen sample manifest missing: " + SAMPLE_TSV)
  entries = [line.rstrip("\n").split("\t") for line in open(SAMPLE_TSV) if line.strip()]
  cfgs, missing = [], []
  for sha, rel in entries:
    p = os.path.join(cfg_dir, rel)
    if os.path.isfile(p):
      actual = _sha256(p)
      if actual != sha:
        raise SystemExit("frozen sample hash mismatch: %s (expected %s, got %s)" % (rel, sha, actual))
    else:
      alt = os.path.join(cfg_dir, _flavor_alt(rel))
      if os.path.isfile(alt): p = alt  #topology-identical sanitized/raw flavor
      else: missing.append(rel); continue
    cfgs.append((rel, _load_gdl(p)))
  if missing:
    raise SystemExit("frozen sample incomplete -- %d of %d files missing "
                     "(full corpus required):\n  " % (len(missing), len(entries))
                     + "\n  ".join(missing))
  return cfgs

def build_trace(edges, seed):
  """One shared operation trace per CFG: remapped insertions in export order,
  then a seeded reachability-preserving teardown of every edge."""
  nodes = {a for a, b in edges} | {b for a, b in edges}
  root = edges[0][0]
  ids = {root: 1}
  for x in sorted(nodes):
    if x not in ids: ids[x] = len(ids) + 1
  edges = [(ids[a], ids[b]) for a, b in edges]
  ops = [("add", a, b) for a, b in edges]
  succ, pred = {1: set()}, {1: set()}
  for a, b in edges:
    for n in (a, b):
      if n not in succ: succ[n] = set(); pred[n] = set()
    succ[a].add(b); pred[b].add(a)
  rng = random.Random(seed)
  #real exports routinely contain blocks unreachable from the entry (the
  #irreducible-LNF paper documents this); the teardown must only protect the
  #vertices that were reachable to begin with, or nothing is ever removable
  seen0 = B._reachable_from(succ, 1)
  while True:
    es = [(a, b) for a in succ for b in succ[a] if a in seen0 and b in seen0]
    if not es: break
    rng.shuffle(es)
    picked = None
    for a, b in es:
      succ[a].remove(b); pred[b].remove(a)
      seen = B._reachable_from(succ, 1)
      if all(x not in seen0 or x in seen or (len(succ[x]) == 0 and len(pred[x]) == 0)
             for x in succ):
        picked = (a, b); break
      succ[a].add(b); pred[b].add(a)
    if picked is None: break
    a, b = picked
    for n in (a, b):
      if n != 1 and n in succ and len(succ[n]) == 0 and len(pred[n]) == 0:
        del succ[n]; del pred[n]
    ops.append(("rem", a, b))
  return ops

def _is_reducible(edges):
  #reducible <=> removing every back edge (head dominates tail) leaves the
  #reachable subgraph acyclic
  nodes = {a for a, b in edges} | {b for a, b in edges}
  root = edges[0][0]
  ids = {root: 1}
  for x in sorted(nodes):
    if x not in ids: ids[x] = len(ids) + 1
  succ = {ids[x]: set() for x in nodes}
  for a, b in edges: succ[ids[a]].add(ids[b])
  seen = B._reachable_from(succ, 1)
  induced = {v: {u for u in succ[v] if u in seen} for v in seen}
  T = dominators.tarjan_doms(1, induced)
  fwd = {v: {u for u in induced[v] if not T.isAncestor(u, v)} for v in induced}
  color = {}
  for s in fwd:
    if s in color: continue
    stack = [(s, iter(fwd[s]))]
    color[s] = 1
    while stack:
      v, it = stack[-1]
      adv = False
      for w in it:
        if color.get(w) == 1: return False
        if w not in color:
          color[w] = 1; stack.append((w, iter(fwd[w]))); adv = True; break
      if not adv:
        color[v] = 2; stack.pop()
  return True

DRIVERS = ("selfdomg-v", "selfdomg-u", "selfdomgx", "sgl", "sglorig", "treesgl", "tarjan", "dbs", "dsnca")

def main(seed=0, per_op_limit=40):
  import csv
  cfg_dir = os.environ.get("CFG_DIR", os.path.join(_ROOT, "cfgs"))
  cfgs = load_frozen_sample(cfg_dir)
  print("frozen sample: %d CFGs from %s" % (len(cfgs), SAMPLE_TSV))
  buckets = {}
  stats = {"cfgs": 0, "ops": 0, "checked": 0, "red": 0}
  raw_rows = []
  for idx, (rel, edges) in enumerate(cfgs):
    n = len({a for a, b in edges} | {b for a, b in edges})
    ops = build_trace(edges, seed + idx)
    ndel = sum(1 for op, _, _ in ops if op == "rem")
    red = _is_reducible(edges)
    drivers = DRIVERS + (("esadecr",) if red else ())
    check = 1 if n <= per_op_limit else 0
    times = {}
    for name in drivers:
      t0 = time.perf_counter()
      times[name] = M.replay(name, 1, ops, check_every=check)
      _ = time.perf_counter() - t0
    stats["cfgs"] += 1; stats["ops"] += len(ops); stats["red"] += red
    if check: stats["checked"] += len(ops) * len(drivers)
    base = times["sgl"][1]
    for name in drivers:
      ta, tr = times[name]
      raw_rows.append({"cfg": rel, "n": n, "ops": len(ops), "dels": ndel,
                       "reducible": red, "per_op_checked": check,
                       "driver": name, "mode": M._driver_mode(name),
                       "add_s": "%.6f" % ta, "rem_s": "%.6f" % tr,
                       "us_per_del": "%.2f" % (1e6 * tr / max(1, ndel)),
                       "rem_over_sgl": ("%.4f" % (tr / base)) if base > 0 else "n/a"})
    key = "<50" if n < 50 else ("50-200" if n <= 200 else ">200")
    buckets.setdefault(key, []).append((n, ndel, times))
    print("cfg %d (%s) n=%d dels=%d red=%d done" % (idx, rel, n, ndel, red), flush=True)
  out = os.path.join(_ROOT, "dom", "data", "dom_realcfg_results.csv")
  os.makedirs(os.path.dirname(out), exist_ok=True)
  with open(out, "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(raw_rows[0]))
    w.writeheader(); w.writerows(raw_rows)
  print("per-CFG raw measurements: %d rows -> %s" % (len(raw_rows), out))
  print("replayed %(cfgs)d CFGs (%(red)d reducible): %(ops)d shared-trace ops; "
        "%(checked)d driver-ops oracle-checked per-op; every replay "
        "end-of-run-oracle checked" % stats)
  for key in ("<50", "50-200", ">200"):
    rows = buckets.get(key, [])
    if not rows: continue
    print("bucket n%s: %d CFGs, mean n=%d" %
          (key, len(rows), sum(r[0] for r in rows) / len(rows)))
    agg = {}
    for n, ndel, times in rows:
      for name, (ta, tr) in times.items():
        a, r, d = agg.get(name, (0.0, 0.0, 0))
        agg[name] = (a + ta, r + tr, d + ndel)
    base = agg["sgl"][1]
    for name in DRIVERS + ("esadecr",):
      if name not in agg: continue
      ta, tr, d = agg[name]
      ratio = ("%6.3f" % (tr / base)) if base > 0 else "   n/a"
      print("  %8s add %8.4fs rem %8.4fs us/del %8.2f rem/sgl %s" %
            (name, ta, tr, 1e6 * tr / max(1, d), ratio))

if __name__ == "__main__":
  main()
