"""Real-CFG experiment for the irreducible paper: replay IDA-exported CFGs through
the full Havlak core (no reducibility filtering); per-op oracle on small CFGs,
final-state oracle on all; back-edge toggle timing vs offline recomputation.

The sample universe is FROZEN: lnf/audit/samples/irred_realcfg_sample.tsv lists
the exact selected topology files (sha256 + corpus-relative path, in replay
order). When the manifest is present the experiment replays exactly those
files and refuses to run if any are missing -- there is no silent resampling
over whatever files happen to exist. Pass --resample to regenerate the
manifest from the seeded sampler over the full corpus (paper numbers then
change and the manuscript must be updated to match)."""
import hashlib, os, sys, time, random, re
_root = str(__import__("pathlib").Path(__file__).resolve().parents[2])
sys.path.insert(0, _root)
sys.path.insert(0, os.path.join(_root, "lnf"))
import dfs
import lnf_verify as v
from lnf_offline import new_algo_loops

LIBS = ["kernel32.dll", "user32.dll", "explorer.exe", "sendmail", "smbd", "vsftpd"]
SAMPLE_TSV = os.path.join(_root, "lnf", "audit", "samples", "irred_realcfg_sample.tsv")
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

def _lib_dir(cfg_dir, lib):
  #canonical flavor = the tracked/public one: sanitized for Windows binaries
  for d in (lib + "_sanitized", lib):
    if os.path.isdir(os.path.join(cfg_dir, d)): return d
  return None

def _corpus_files(cfg_dir):
  out = []
  for lib in LIBS:
    d = _lib_dir(cfg_dir, lib)
    if d is None: continue
    base = os.path.join(cfg_dir, d)
    out.extend(d + "/" + f for f in sorted(os.listdir(base)) if f.endswith(".gdl"))
  return out

def _sha256(path):
  with open(path, "rb") as fp:
    return hashlib.sha256(fp.read()).hexdigest()

def _flavor_alt(rel):
  lib, _, fname = rel.partition("/")
  alt = lib[:-len("_sanitized")] if lib.endswith("_sanitized") else lib + "_sanitized"
  return alt + "/" + fname

def frozen_sample_status(cfg_dir):
  """(missing, total) for the frozen sample against cfg_dir, resolving the
  topology-identical *_sanitized/raw flavor fallback; total == 0 if no
  manifest exists."""
  if not os.path.exists(SAMPLE_TSV): return 0, 0
  entries = [line.rstrip("\n").split("\t") for line in open(SAMPLE_TSV) if line.strip()]
  missing = sum(1 for _, rel in entries
                if not os.path.isfile(os.path.join(cfg_dir, rel))
                and not os.path.isfile(os.path.join(cfg_dir, _flavor_alt(rel))))
  return missing, len(entries)

def load_frozen_sample(cfg_dir):
  entries = [line.rstrip("\n").split("\t") for line in open(SAMPLE_TSV) if line.strip()]
  cfgs, missing = [], []
  for sha, rel in entries:
    p = os.path.join(cfg_dir, rel)
    if os.path.isfile(p):
      actual = _sha256(p)
      if actual != sha:
        raise SystemExit("frozen sample hash mismatch: %s (expected %s, got %s)" % (rel, sha, actual))
    else:
      #the other flavor of the same export is topology-identical (sanitization
      #strips labels only); accept it with a notice, without the hash check
      alt = os.path.join(cfg_dir, _flavor_alt(rel))
      if os.path.isfile(alt):
        print("frozen sample: %s resolved via flavor fallback" % rel)
        p = alt
      else:
        missing.append(rel); continue
    cfgs.append((rel, _load_gdl(p)))
  if missing:
    raise SystemExit("frozen sample incomplete -- %d of %d files missing "
                     "(full corpus required; the artifact bundles only the "
                     "open-source subset):\n  " % (len(missing), len(entries))
                     + "\n  ".join(missing))
  return cfgs

def draw_sample(cfg_dir, limit, seed):
  rng = random.Random(seed)
  files = _corpus_files(cfg_dir)
  pool = []
  for rel in files:
    edges = _load_gdl(os.path.join(cfg_dir, rel))
    if 20 <= len(edges) <= 300: pool.append((rel, edges))
  rng.shuffle(pool)
  sample = pool[:limit]
  os.makedirs(os.path.dirname(SAMPLE_TSV), exist_ok=True)
  with open(SAMPLE_TSV, "w", newline="\n") as fp:
    for rel, _ in sample:
      fp.write(_sha256(os.path.join(cfg_dir, rel)) + "\t" + rel + "\n")
  print("wrote frozen sample manifest: %s (%d files)" % (SAMPLE_TSV, len(sample)))
  return sample

def _jungle_check_irr(op, succ, pred, d, l):
  #per-op oracle relative to the maintained jungle (multi-source states arise
  #mid-replay when an edge's target precedes its source; fully supported)
  base = v.adapt_offline_havlak(new_algo_loops(succ, d[1]))
  cur = (list(l[0]), l[1], l[2], l[3])
  if (list(base[0]), base[1], base[2], base[3]) != cur:
    raise ValueError("dynamic LNF diverged from oracle", op, base, cur)

def replay_cfg(edges, per_op_oracle=False):
  nodes = {a for a, b in edges} | {b for a, b in edges}
  root = edges[0][0]
  #remap ids FIRST (node 0 would collide with the DFS virtual root)
  ids = {root: 1}
  for x in sorted(nodes):
    if x not in ids: ids[x] = len(ids) + 1
  edges = [(ids[a], ids[b]) for a, b in edges]
  root = 1
  succ, pred, d, l = v._lnf_seq_state(root)
  accepted = 0
  for a, b in edges: #arbitrary order: multi-source insertion is fully general
    v._lnf_seq_add(succ, pred, d, l, a, b); accepted += 1
    if per_op_oracle: _jungle_check_irr(("add", a, b), succ, pred, d, l)
  _jungle_check_irr(("final",), succ, pred, d, l)
  return root, succ, pred, d, l, accepted, 0

def main(limit=80, seed=0):
  rng = random.Random(seed)
  cfg_dir = os.environ.get("CFG_DIR", os.path.join(_root, "cfgs"))
  if os.path.exists(SAMPLE_TSV) and "--resample" not in sys.argv:
    cfgs = load_frozen_sample(cfg_dir)
    print("frozen sample: %d CFGs from %s" % (len(cfgs), SAMPLE_TSV))
  else:
    cfgs = draw_sample(cfg_dir, limit, seed)
  stats = {"cfgs": 0, "acc": 0, "unreach": 0, "checked_per_op": 0, "irr": 0}
  buckets = {}
  for rel, edges in cfgs:
    n = len({a for a, b in edges} | {b for a, b in edges})
    root, succ, pred, d, l, acc, unr = replay_cfg(edges, per_op_oracle=(n <= 40))
    print("cfg %d (%s) n=%d irr=%d done" % (stats["cfgs"], rel, n, l[0][2]), flush=True)
    stats["cfgs"] += 1; stats["acc"] += acc; stats["unreach"] += unr
    if n <= 40: stats["checked_per_op"] += acc
    if l[0][2] > 0: stats["irr"] += 1
    bes = [(a, b) for a in succ for b in succ[a] if a != b and dfs.do_isBackEdge(d[0], d[1], a, b)]
    if not bes: continue
    a, b = rng.choice(bes)
    rounds = 20
    t0 = time.perf_counter()
    for _ in range(rounds):
      v._lnf_seq_rem(root, succ, pred, d, l, a, b)
      v._lnf_seq_add(succ, pred, d, l, a, b)
    tdyn = (time.perf_counter() - t0) / (2 * rounds)
    t0 = time.perf_counter()
    for _ in range(rounds):
      new_algo_loops(succ, dfs.do_dfs([root], succ, d[1])[1])
    trec = (time.perf_counter() - t0) / rounds
    key = "<50" if n < 50 else ("50-200" if n <= 200 else ">200")
    buckets.setdefault(key, []).append((n, tdyn, trec))
  print("replayed %(cfgs)d CFGs (%(irr)d containing irreducible loops): %(acc)d insertions, %(unreach)d unreachable-skipped; %(checked_per_op)d ops oracle-checked per-op" % stats)
  for key in ("<50", "50-200", ">200"):
    rows = buckets.get(key, [])
    if not rows: continue
    md = sum(r[1] for r in rows) / len(rows)
    mr = sum(r[2] for r in rows) / len(rows)
    print("bucket n%s: %d CFGs, mean n=%d | dynamic %.1f us/op | recompute %.1f us/op | ratio %.1fx" %
          (key, len(rows), sum(r[0] for r in rows) / len(rows), 1e6 * md, 1e6 * mr, mr / md))

if __name__ == "__main__":
  main()
