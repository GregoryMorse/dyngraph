"""
bench_paper.py -- Rigorous experiments for the dynamic LexBFS manuscript
(second review-response protocol; supersedes the first bench_paper
protocol and the retired bench_m6.py).

Protocol, one line per repaired defect:
  * Cyclic garbage never accumulates across timed regions: pivot-tree
    nodes are cyclic (parent/child references), so every timed region
    is bracketed by explicit collections; automatic collection is
    suspended only WITHIN each timed core call (see Timing below) and
    re-enabled immediately after, symmetrically for both methods.
  * Dynamic maintenance and static rebuilding run in SEPARATE FRESH
    PROCESSES over the same precomputed operation sequence (worker
    mode, invoked by the aggregator via subprocess).
  * The common graph mutation (adjacency-set update) happens OUTSIDE
    both timed regions; only the maintainer / rebuild call is timed.
  * A full warm-up pass precedes every timed pass.
  * 10 independent seeds per configuration; ONE summary per run; the
    aggregator reports across-run medians with bootstrap 95% CIs and
    within-run IQRs.
  * Memory: certificate node count over the bound 2*(n+m_current)+3
    with END-OF-RUN n and m, summarized across all seeds; peak RSS
    (bytes) reported per process.
  * W is a PRIMITIVE-OPERATION PROXY (pops + fringe-node traversals +
    succ/pred scans + events recorded); it omits list construction,
    dictionary operations and allocation, and is labeled accordingly.
  * 'ktree-init' / 'interval-init' are directed-update workloads
    INITIALIZED from symmetrized k-trees / interval graphs; after the
    first directed update the graph need not remain in the class.
  * The adversarial instance is the paper's order-instability
    construction -- a directed path with a toggled shortcut: every
    valid order of one graph lies at Hamming distance >= n-3 from
    every valid order of the other, so a single in-place
    materialization of the position arrays writes Omega(n) entries
    per update.  (Scoped claim: a maintainer may cache both versions;
    the theorem bounds output distance, not all data structures.
    The earlier star instance was only an implementation stress
    case: a valid updated order exists that moves 2 positions.)

Metrics per op:
    P       = |{v : sigma(v) changed}|   (moved explicit positions)
    E       = |event-fingerprint symmetric difference|,
              fingerprint = (time, pivot, kind, span(hit), span(miss))
    W_proxy = pops + fringe node traversals + succ/pred scans + events
Ratios are medians of PER-OP ratios, never ratios of medians.

Statistics (review round 4): "median" is the CONVENTIONAL median
(statistics.median: mean of the two middle order statistics for even
counts); every other quantile uses linear interpolation between
closest ranks (index q*(k-1)); the bootstrap resamples that same
median.

Timing (review round 4): automatic cyclic collection is DISABLED
inside each timed core region and re-enabled immediately after, so no
timed call absorbs an automatic collection triggered by its own
allocations; explicit reclamation (del + gc.collect) runs outside the
core timer, symmetrically for both methods, and its duration is
reported separately as the END-TO-END figure (core + reclamation).

Baselines (review round 4): 'static-certificate' (worker_reb) rebuilds
the full equivalent state -- order, tree, levels, pivot tree -- the
primary, equivalent-output comparison; 'static-order' (worker_rebord)
reruns plain LexBFS producing order, tree and levels but NO pivot
tree, an under-producing secondary reference for readers who only
want a current order.

Output: paper_data5.json + console tables + bfs_paper/tab_*_rows.tex + raw/*.json.gz.
Usage:  python bench_paper.py            (aggregator; spawns workers)
        python bench_paper.py --worker fam n seed mode num_ops
"""

import sys, os, json, gzip, random, time, gc, platform, statistics, subprocess
import hashlib
from datetime import datetime, timezone
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(              # repo root: graph.py
    os.path.dirname(os.path.abspath(__file__))))

import graph
import lex_cert
from lex_cert import build_certificate
from bfs_dec import do_dec_remove_edge, _validate_state
from bfs_inc import do_inc_add_edge
from bfs_tree import BFSTree
from adjacency import LinkedAdjacency, link_rows

SEEDS = tuple(range(1, 11))
NUM_OPS = 400


# ═════════════════════════════════════════════════════════════════════════════
# Graph families
# ═════════════════════════════════════════════════════════════════════════════

def fam_er(n, seed, mfac):
    rng = random.Random(seed)
    succ = {v: set() for v in range(1, n + 1)}
    while sum(len(s) for s in succ.values()) < mfac * n:
        a, b = rng.randint(1, n), rng.randint(1, n)
        if a != b:
            succ[a].add(b)
    return succ


def fam_path(n, seed):
    return {v: ({v + 1} if v < n else set()) for v in range(1, n + 1)}


def fam_star(n, seed):
    succ = {v: set() for v in range(1, n + 1)}
    succ[1] = set(range(2, n + 1))
    return succ


def fam_layers(n, seed, width=10):
    """Stack of complete bipartite layers of the given width."""
    succ = {v: set() for v in range(1, n + 1)}
    layers = [list(range(i, min(i + width, n + 1)))
              for i in range(2, n + 1, width)]
    succ[1] = set(layers[0]) if layers else set()
    for la, lb in zip(layers, layers[1:]):
        for a in la:
            succ[a].update(lb)
    return succ


def fam_ktree(n, seed, k=3):
    """Symmetrized random k-tree used as the INITIAL state of a
    directed-update workload (class membership is not preserved)."""
    rng = random.Random(seed)
    succ = {v: set() for v in range(1, n + 1)}
    base = list(range(1, k + 2))
    for a in base:
        for b in base:
            if a != b:
                succ[a].add(b)
    cliques = [tuple(base)]
    for v in range(k + 2, n + 1):
        c = rng.choice(cliques)
        c = tuple(rng.sample(c, k))
        for u in c:
            succ[v].add(u)
            succ[u].add(v)
        for u in c:
            cliques.append(tuple(w for w in c if w != u) + (v,))
        cliques.append(c + (v,))
    return succ


def fam_interval(n, seed):
    """Symmetrized random interval graph used as the INITIAL state of a
    directed-update workload (class membership is not preserved)."""
    rng = random.Random(seed)
    iv = {}
    for v in range(1, n + 1):
        a = rng.random()
        iv[v] = (a, a + rng.random() * 0.2)
    succ = {v: set() for v in range(1, n + 1)}
    vs = sorted(iv, key=lambda v: iv[v][0])
    for i, a in enumerate(vs):
        for b in vs[i + 1:]:
            if iv[b][0] > iv[a][1]:
                break
            succ[a].add(b)
            succ[b].add(a)
    return succ


def fam_disc(n, seed):
    """Two ER halves; only the root's half is reachable (residue load)."""
    rng = random.Random(seed)
    h = n // 2
    succ = {v: set() for v in range(1, n + 1)}
    for _ in range(2 * h):
        a, b = rng.randint(1, h), rng.randint(1, h)
        if a != b:
            succ[a].add(b)
    for _ in range(2 * (n - h)):
        a = rng.randint(h + 1, n)
        b = rng.randint(h + 1, n)
        if a != b:
            succ[a].add(b)
    return succ


FAMILIES = {
    "er-sparse":     lambda n, s: fam_er(n, s, 2),
    "er-dense":      lambda n, s: fam_er(n, s, 8),
    "path":          fam_path,
    "star":          fam_star,
    "layers":        fam_layers,
    "ktree-init":    fam_ktree,
    "interval-init": fam_interval,
    "disc":          fam_disc,
}


# ═════════════════════════════════════════════════════════════════════════════
# Valid workload generation (explicit pools, precomputed op sequence)
# ═════════════════════════════════════════════════════════════════════════════

def make_ops(succ0, num_ops, seed, p_add=0.5):
    """Precompute a valid mixed op sequence against an edge-set copy.
    Deletions sample uniformly from present arcs, insertions from
    absent non-loop arcs; pools are updated after every op."""
    rng = random.Random(seed)
    verts = list(succ0)
    present = [(a, b) for a in succ0 for b in succ0[a] if a != b]
    pset = set(present)
    ops = []
    for _ in range(num_ops):
        add = (rng.random() < p_add or not present)
        if add:
            for _ in range(200):                    # rejection sampling
                a = rng.choice(verts)
                b = rng.choice(verts)
                if a != b and (a, b) not in pset:
                    break
            else:
                add = False                         # graph nearly complete
        if add:
            ops.append(("add", a, b))
            pset.add((a, b))
            present.append((a, b))
        else:
            if not present:
                break
            i = rng.randrange(len(present))
            a, b = present[i]
            present[i] = present[-1]
            present.pop()
            pset.discard((a, b))
            ops.append(("del", a, b))
    return ops


def config_ops(fam, n, seed, num_ops):
    """Deterministic (family, n, seed) -> (initial graph, op sequence);
    identical in the dynamic and rebuild worker processes."""
    succ0 = FAMILIES[fam](n, seed)
    ops = make_ops(succ0, num_ops, seed * 977 + n)
    return succ0, ops


# ═════════════════════════════════════════════════════════════════════════════
# Certificate fingerprints (iterative; canonical definition for E)
# ═════════════════════════════════════════════════════════════════════════════

def event_set(cert, bfs_int):
    """One fingerprint per recorded event:
    (time, pivot, kind, span(child0), span(child1)) where spans are
    popped-leaf position intervals (None for residue-only subtrees).
    Iterative post-order."""
    events = set()
    span = {}
    order = []
    stack = [cert.root]
    while stack:                                   # collect post-order
        c = stack.pop()
        order.append(c)
        stack.extend(c.children)
    for c in reversed(order):
        if not c.children:
            pos = [bfs_int[v] for v in c.members if v in bfs_int]
            span[id(c)] = (min(pos), max(pos)) if pos else None
        else:
            s0, s1 = span[id(c.children[0])], span[id(c.children[1])]
            c0 = c.children[0]
            events.add((c0.time, c0.pivot, c0.side, s0, s1))
            lo = [s[0] for s in (s0, s1) if s]
            span[id(c)] = (min(lo), max(s[1] for s in (s0, s1) if s)) \
                if lo else None
    return events


# ═════════════════════════════════════════════════════════════════════════════
# Process utilities
# ═════════════════════════════════════════════════════════════════════════════

def peak_rss_bytes():
    """Peak resident set size of the CURRENT process, in bytes."""
    if os.name == "nt":
        import ctypes
        from ctypes import wintypes

        class PMC(ctypes.Structure):
            _fields_ = [("cb", wintypes.DWORD),
                        ("PageFaultCount", wintypes.DWORD),
                        ("PeakWorkingSetSize", ctypes.c_size_t),
                        ("WorkingSetSize", ctypes.c_size_t),
                        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                        ("QuotaPagedPoolUsage", ctypes.c_size_t),
                        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                        ("PagefileUsage", ctypes.c_size_t),
                        ("PeakPagefileUsage", ctypes.c_size_t)]

        pmc = PMC()
        pmc.cb = ctypes.sizeof(PMC)
        kernel32 = ctypes.windll.kernel32
        kernel32.GetCurrentProcess.restype = ctypes.c_void_p
        h = kernel32.GetCurrentProcess()
        fn = getattr(kernel32, "K32GetProcessMemoryInfo",
                     None) or ctypes.windll.psapi.GetProcessMemoryInfo
        fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(PMC),
                       wintypes.DWORD]
        fn.restype = wintypes.BOOL
        if fn(h, ctypes.byref(pmc), ctypes.sizeof(PMC)):
            return int(pmc.PeakWorkingSetSize)
        return None
    import resource
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024


# ═════════════════════════════════════════════════════════════════════════════
# Worker passes (run in a fresh process each)
# ═════════════════════════════════════════════════════════════════════════════

def classify(kind, x, y, bfs_int):
    """Predict inertness from the pre-op state (mirrors the guards)."""
    if x == y or x not in bfs_int:
        return True
    if y in bfs_int and bfs_int[x] > bfs_int[y]:
        return True
    return False


def mutate(kind, x, y, succ, pred):
    """The common graph mutation -- OUTSIDE every timed region."""
    if kind == "del":
        succ[x].discard(y)
        pred[y].discard(x)
    else:
        succ.setdefault(x, LinkedAdjacency()).add(y)
        pred.setdefault(y, LinkedAdjacency()).add(x)


def maintain(kind, x, y, succ, pred, eT, bi, br, bl, cert):
    if kind == "del":
        do_dec_remove_edge(succ, pred, eT, bi, br, bl, x, y, is_lex=cert)
    else:
        do_inc_add_edge(succ, eT, bi, br, bl, x, y, is_lex=cert, pred=pred)


def _adjacency(succ0):
    succ = {k: LinkedAdjacency(v) for k, v in succ0.items()}
    pred = link_rows(graph.succ_to_pred(succ))
    return succ, pred


def _fresh(succ0):
    succ, pred = _adjacency(succ0)
    cert, eT, bi, br, bl = build_certificate(1, succ, pred)
    return succ, pred, eT, bi, br, bl, cert


def worker_dyn(fam, n, seed, num_ops):
    """Dynamic-maintainer timing + instrumentation.

    Controlled-construction GC protocol v2: automatic cyclic
    collection is DISABLED during each timed core region and
    re-enabled immediately after; explicit gc.collect() runs OUTSIDE
    the core timer -- after the warm-up and after every op -- and the
    per-op collection's duration (reclamation of subtrees detached by
    that op) is added to the separately reported END-TO-END figure."""
    succ0, ops = config_ops(fam, n, seed, num_ops)

    # warm-up: the FULL sequence, untimed, on scratch state
    succ, pred, eT, bi, br, bl, cert = _fresh(succ0)
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)
        maintain(kind, x, y, succ, pred, eT, bi, br, bl, cert)
    del succ, pred, eT, bi, br, bl, cert
    gc.collect()

    # timed pass (mutation and collection outside the timer)
    succ, pred, eT, bi, br, bl, cert = _fresh(succ0)
    gc.collect()
    dyn_us, dyn_us_e2e, inert = [], [], []
    for kind, x, y in ops:
        inert.append(classify(kind, x, y, bi))
        mutate(kind, x, y, succ, pred)
        gc.disable()                    # no automatic collection mid-op
        t0 = time.perf_counter_ns()
        maintain(kind, x, y, succ, pred, eT, bi, br, bl, cert)
        t1 = time.perf_counter_ns()
        gc.enable()
        t2 = time.perf_counter_ns()
        gc.collect()                    # reclaim detached subtrees
        t3 = time.perf_counter_ns()
        dyn_us.append((t1 - t0) / 1000)
        dyn_us_e2e.append((t1 - t0 + t3 - t2) / 1000)

    # instrumented pass on the identical sequence (fresh state)
    succ, pred, eT, bi, br, bl, cert = _fresh(succ0)
    P, E, W, pops, T_frac, reach_delta = [], [], [], [], [], []
    for i, (kind, x, y) in enumerate(ops):
        ev0 = event_set(cert, bi)
        pos0 = dict(bi)
        n0 = len(bi)
        T = bi.get(x)
        mutate(kind, x, y, succ, pred)
        lex_cert.RESUME_STATS = stats = {}
        maintain(kind, x, y, succ, pred, eT, bi, br, bl, cert)
        lex_cert.RESUME_STATS = None
        ev1 = event_set(cert, bi)
        P.append(sum(1 for v in set(pos0) | set(bi)
                     if pos0.get(v) != bi.get(v)))
        E.append(len(ev1 ^ ev0))
        W.append(stats.get("pops", 0) + stats.get("fringe_nodes", 0) +
                 stats.get("succ_scanned", 0) +
                 stats.get("pred_scanned", 0) +
                 stats.get("events_recorded", 0))
        pops.append(stats.get("pops", 0))
        T_frac.append(round(T / max(1, n0), 3) if T else None)
        reach_delta.append(len(bi) - n0)
        if (i + 1) % 100 == 0:
            _validate_state(succ, pred, eT, bi, br, bl, cert,
                            f"bench {fam}-n{n}-s{seed} op {i}")

    m_end = sum(len(s) for s in succ.values())
    return dict(kind=[k for k, _, _ in ops], inert=inert, dyn_us=dyn_us,
                dyn_us_e2e=dyn_us_e2e,
                P=P, E=E, W=W, pops=pops, T_frac=T_frac,
                reach_delta=reach_delta,
                cert_nodes=cert.size(), n_end=len(succ), m_end=m_end,
                m0=sum(len(s) for s in succ0.values()),
                peak_rss=peak_rss_bytes())


def worker_reb(fam, n, seed, num_ops):
    """Static-rebuild timing on the SAME evolving graph.

    Same controlled-construction GC protocol as worker_dyn: warm-up
    executes the complete evolving rebuild sequence untimed; each
    timed call retains its result, and the result is destroyed and
    collected OUTSIDE the timed region, so no timed rebuild pays for
    a predecessor's cyclic garbage."""
    succ0, ops = config_ops(fam, n, seed, num_ops)

    # warm-up: the FULL evolving rebuild sequence, untimed
    succ, pred = _adjacency(succ0)
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)
        build_certificate(1, succ, pred)
    del succ, pred
    gc.collect()

    succ, pred = _adjacency(succ0)
    gc.collect()
    reb_us, reb_us_e2e = [], []
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)              # outside the timer
        gc.disable()
        t0 = time.perf_counter_ns()
        result = build_certificate(1, succ, pred)
        t1 = time.perf_counter_ns()
        gc.enable()
        t2 = time.perf_counter_ns()
        del result
        gc.collect()
        t3 = time.perf_counter_ns()
        reb_us.append((t1 - t0) / 1000)
        reb_us_e2e.append((t1 - t0 + t3 - t2) / 1000)
    return dict(reb_us=reb_us, reb_us_e2e=reb_us_e2e,
                peak_rss=peak_rss_bytes())


def static_order(virtual_root, succ, pred):
    """Order-only static baseline: bfs_lex.do_lex_bfs's loop VERBATIM
    minus its final self-check assertion (validation must not be
    timed; output equivalence of the reference is established by the
    test suites).  Produces order, BFS tree and level boundaries -- NO
    pivot tree -- so it under-produces the maintained state."""
    eT = BFSTree(virtual_root, use_depth=True)
    bfs_int, bfs_revint, bfs_level = {}, {}, [1]
    parts, t, reachable = (graph.PartitionRefinement(succ.keys()), 1,
                           {virtual_root})
    parts.split(virtual_root)
    while True:
        x = parts.pop()
        bfs_int[x] = t
        bfs_revint[t] = x
        if x != virtual_root and bfs_revint[t - 1] != virtual_root and \
           eT.level[x] != eT.level[bfs_revint[t - 1]]:
            bfs_level.append(t - 1)
        t += 1
        priors = {}
        for y in succ[x]:
            if x == y:
                continue
            reachable.add(y)
            s = parts.find(y)
            if s is not None:
                if y not in eT.pred:
                    eT.add_node(y)
                    eT.add_edge(x, y)
                if s in priors:
                    parts.move(y, priors[s])
                else:
                    priors[s] = parts.split(y)
        x = parts.next(None)
        if x is None or x not in reachable:
            break
    return eT, bfs_int, bfs_revint, bfs_level


def worker_rebord(fam, n, seed, num_ops):
    """Order-only static baseline timing: rerun plain LexBFS (order,
    tree, levels; NO pivot tree) on the same evolving graph, under the
    same GC protocol as worker_reb."""
    succ0, ops = config_ops(fam, n, seed, num_ops)

    succ, pred = _adjacency(succ0)
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)
        static_order(1, succ, pred)
    del succ, pred
    gc.collect()

    succ, pred = _adjacency(succ0)
    gc.collect()
    ord_us = []
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)
        gc.disable()
        t0 = time.perf_counter_ns()
        result = static_order(1, succ, pred)
        t1 = time.perf_counter_ns()
        gc.enable()
        del result
        gc.collect()
        ord_us.append((t1 - t0) / 1000)
    return dict(ord_us=ord_us, peak_rss=peak_rss_bytes())


def worker_dynmem(fam, n, seed, num_ops):
    """Dedicated memory worker: dynamic maintenance ONLY -- no warm-up,
    no timing lists, no instrumentation snapshots -- so peak RSS
    measures the maintained algorithm, not the harness.  An explicit
    gc.collect() runs after every op, SYMMETRIC with worker_rebmem
    (artifact audit), so both peaks reflect promptly reclaimed cyclic
    garbage."""
    succ0, ops = config_ops(fam, n, seed, num_ops)
    succ, pred, eT, bi, br, bl, cert = _fresh(succ0)
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)
        maintain(kind, x, y, succ, pred, eT, bi, br, bl, cert)
        gc.collect()
    return dict(peak_rss=peak_rss_bytes())


def worker_rebmem(fam, n, seed, num_ops):
    """Dedicated memory worker: per-op rebuild ONLY (one live
    certificate at a time, collected between ops)."""
    succ0, ops = config_ops(fam, n, seed, num_ops)
    succ, pred = _adjacency(succ0)
    for kind, x, y in ops:
        mutate(kind, x, y, succ, pred)
        result = build_certificate(1, succ, pred)
        del result
        gc.collect()
    return dict(peak_rss=peak_rss_bytes())


# ═════════════════════════════════════════════════════════════════════════════
# Aggregation
# ═════════════════════════════════════════════════════════════════════════════

def pct(vals, q):
    """Conventional median for q=0.5 (statistics.median: mean of the
    two middle order statistics for even counts); every other quantile
    is linear interpolation between closest ranks at index q*(k-1)."""
    if not vals:
        return None
    if q == 0.5:
        return statistics.median(vals)
    vals = sorted(vals)
    idx = q * (len(vals) - 1)
    lo = int(idx)
    hi = min(lo + 1, len(vals) - 1)
    return vals[lo] + (vals[hi] - vals[lo]) * (idx - lo)


def boot_ci(vals, iters=2000, seed=0):
    """Bootstrap 95% CI of the median across independent runs (the
    resampled statistic is the same conventional median as pct)."""
    if not vals:
        return None
    rng = random.Random(seed)
    k = len(vals)
    meds = sorted(pct([vals[rng.randrange(k)] for _ in range(k)], .5)
                  for _ in range(iters))
    return [round(meds[int(.025 * iters)], 3),
            round(meds[int(.975 * iters)], 3)]


def summarize_run(dyn, reb, rord):
    """ONE summary per (family, n, seed) run."""
    n_ops = len(dyn["dyn_us"])
    recs = [dict(kind=dyn["kind"][i], inert=dyn["inert"][i],
                 dyn_us=dyn["dyn_us"][i], reb_us=reb["reb_us"][i],
                 dyn_e2e=dyn["dyn_us_e2e"][i], reb_e2e=reb["reb_us_e2e"][i],
                 ord_us=rord["ord_us"][i],
                 P=dyn["P"][i], E=dyn["E"][i], W=dyn["W"][i],
                 pops=dyn["pops"][i], T_frac=dyn["T_frac"][i],
                 reach_delta=dyn["reach_delta"][i])
            for i in range(n_ops)]
    out = {"counts": {}, "reach_gain": sum(1 for r in recs
                                           if r["reach_delta"] > 0),
           "reach_loss": sum(1 for r in recs if r["reach_delta"] < 0)}
    classes = {
        "inert": [r for r in recs if r["inert"]],
        "add":   [r for r in recs if not r["inert"] and r["kind"] == "add"],
        "del":   [r for r in recs if not r["inert"] and r["kind"] == "del"],
    }
    out["counts"] = {k: len(v) for k, v in classes.items()}
    out["inert_frac"] = round(len(classes["inert"]) / max(1, n_ops), 4)
    for k, rs in classes.items():
        if not rs:
            continue
        dyn_v = [r["dyn_us"] for r in rs]
        speed = [r["reb_us"] / r["dyn_us"] for r in rs if r["dyn_us"] > 0]
        speed_e2e = [r["reb_e2e"] / r["dyn_e2e"] for r in rs
                     if r["dyn_e2e"] > 0]
        speed_ord = [r["ord_us"] / r["dyn_us"] for r in rs
                     if r["dyn_us"] > 0]
        s = dict(dyn_us_p50=round(pct(dyn_v, .5), 1),
                 dyn_us_iqr=[round(pct(dyn_v, .25), 1),
                             round(pct(dyn_v, .75), 1)],
                 dyn_us_e2e_p50=round(pct([r["dyn_e2e"] for r in rs],
                                          .5), 1),
                 reb_us_p50=round(pct([r["reb_us"] for r in rs], .5), 1),
                 reb_us_e2e_p50=round(pct([r["reb_e2e"] for r in rs],
                                          .5), 1),
                 ord_us_p50=round(pct([r["ord_us"] for r in rs], .5), 1),
                 speedup_p50=round(pct(speed, .5), 2),
                 speedup_p10=round(pct(speed, .1), 2),
                 speedup_e2e_p50=round(pct(speed_e2e, .5), 2),
                 speedup_ord_p50=round(pct(speed_ord, .5), 2),
                 speedup_ord_p10=round(pct(speed_ord, .1), 2))
        if k != "inert":
            wp = [r["W"] / max(1, r["P"] + r["E"]) for r in rs]
            s.update(P_p50=pct([r["P"] for r in rs], .5),
                     P_p90=pct([r["P"] for r in rs], .9),
                     E_p50=pct([r["E"] for r in rs], .5),
                     W_p50=pct([r["W"] for r in rs], .5),
                     W_over_PE_p50=round(pct(wp, .5), 2),
                     W_over_PE_p90=round(pct(wp, .9), 2))
        out[k] = s
    ni = [r for r in recs if not r["inert"] and r["T_frac"] is not None]
    if ni:
        buckets = {}
        for r in ni:
            buckets.setdefault(min(3, int(r["T_frac"] * 4)),
                               []).append(r["dyn_us"])
        out["dyn_us_by_Tquartile"] = {f"q{b + 1}": round(pct(v, .5), 1)
                                      for b, v in sorted(buckets.items())}
    out["mem_ratio"] = round(dyn["cert_nodes"] /
                             (2 * (dyn["n_end"] + dyn["m_end"]) + 3), 3)
    out["cert_nodes"] = dyn["cert_nodes"]
    out["m0"], out["m_end"] = dyn["m0"], dyn["m_end"]
    out["peak_rss_dyn"], out["peak_rss_reb"] = (dyn["peak_rss"],
                                                reb["peak_rss"])
    return out


def aggregate_runs(runs):
    """Across-run medians + bootstrap 95% CIs of the headline numbers."""
    agg = {"runs": len(runs)}

    def collect(path):
        vals = []
        for r in runs:
            v = r
            for k in path:
                v = v.get(k) if isinstance(v, dict) else None
                if v is None:
                    break
            if v is not None:
                vals.append(v)
        return vals

    for cls in ("inert", "add", "del"):
        for stat in ("dyn_us_p50", "dyn_us_e2e_p50", "reb_us_p50",
                     "reb_us_e2e_p50", "ord_us_p50", "speedup_p50",
                     "speedup_p10", "speedup_e2e_p50", "speedup_ord_p50",
                     "speedup_ord_p10", "W_over_PE_p50", "P_p50", "P_p90",
                     "E_p50", "W_p50"):
            vals = collect((cls, stat))
            if vals:
                agg[f"{cls}.{stat}"] = dict(
                    median=round(pct(vals, .5), 3), ci95=boot_ci(vals))
    for stat in ("mem_ratio", "inert_frac", "m0"):
        vals = collect((stat,))
        if vals:
            agg[stat] = dict(median=round(pct(vals, .5), 4),
                             min=min(vals), max=max(vals))
    counts = {}
    for r in runs:
        for k, v in r["counts"].items():
            counts[k] = counts.get(k, 0) + v
    agg["counts_total"] = counts
    agg["reach_gain"] = sum(r["reach_gain"] for r in runs)
    agg["reach_loss"] = sum(r["reach_loss"] for r in runs)
    agg["peak_rss_dyn_max"] = max(r["peak_rss_dyn"] for r in runs)
    agg["peak_rss_reb_max"] = max(r["peak_rss_reb"] for r in runs)
    qt = {}
    for r in runs:
        for k, v in r.get("dyn_us_by_Tquartile", {}).items():
            qt.setdefault(k, []).append(v)
    agg["dyn_us_by_Tquartile_median"] = {
        k: round(pct(v, .5), 1) for k, v in sorted(qt.items())}
    return agg


# ═════════════════════════════════════════════════════════════════════════════
# LaTeX table emission (manuscript tables come straight from the artifact)
# ═════════════════════════════════════════════════════════════════════════════

TABLE_ROWS = [
    ("er-sparse-n1000",    "ER $m{=}2n$"),
    ("er-dense-n1000",     "ER $m{=}8n$"),
    ("path-n300",          "path"),
    ("star-n300",          "star"),
    ("layers-n300",        "layers"),
    ("ktree-init-n300",    "$k$-tree-init"),
    ("interval-init-n300", "interval-init"),
    ("disc-n300",          "disconnected"),
]


def _fmt_stat(a, key):
    s = a.get(key, {})
    ci = s.get("ci95") or [float("nan")] * 2
    return f"{s.get('median'):.2f} [{ci[0]:.2f},\\,{ci[1]:.2f}]"


def _fmt_sp(a, cls):
    return _fmt_stat(a, f"{cls}.speedup_p50")


def emit_tables(results, outdir):
    """Write the manuscript's table bodies directly from the aggregate
    data, so JSON, console and paper cannot diverge."""
    lines_c, lines_h, lines_o = [], [], []
    for key, disp in TABLE_ROWS:
        a = results[key]["aggregate"]
        m0 = a["m0"]["median"]
        pin = round(100 * a["inert_frac"]["median"])
        iu = a["inert.dyn_us_p50"]["median"]
        du = a["del.dyn_us_p50"]["median"]
        au = a["add.dyn_us_p50"]["median"]
        lines_c.append(
            f"{disp} & {m0:g} & {pin} & {iu:.1f} & {du:.0f} & "
            f"{_fmt_sp(a, 'del')} & {au:.0f} & {_fmt_sp(a, 'add')}\\\\")
        w = a["del.W_over_PE_p50"]
        ci = w["ci95"]
        lines_h.append(
            f"{disp} & {a['del.P_p50']['median']:g}/"
            f"{a['del.P_p90']['median']:g} & "
            f"{a['del.E_p50']['median']:g} & "
            f"{a['del.W_p50']['median']:g} & "
            f"{w['median']:g} [{ci[0]:g},\\,{ci[1]:g}]\\\\")
        odu = a["del.ord_us_p50"]["median"]
        oau = a["add.ord_us_p50"]["median"]
        lines_o.append(
            f"{disp} & {_fmt_stat(a, 'del.speedup_e2e_p50')} & "
            f"{_fmt_stat(a, 'add.speedup_e2e_p50')} & {odu:.0f} & "
            f"{_fmt_stat(a, 'del.speedup_ord_p50')} & {oau:.0f} & "
            f"{_fmt_stat(a, 'add.speedup_ord_p50')}\\\\")
    # complete tabular environments (an \input inside a tabular body
    # breaks TeX's alignment scanning at end-of-file)
    head_c = ("\\begin{tabular}{lrrrrlrl}\n\\toprule\n"
              "family & $m_0$ & \\%inert & inert $\\mu$s & del $\\mu$s"
              " & del sp & add $\\mu$s & add sp\\\\\n\\midrule\n")
    head_h = ("\\begin{tabular}{lrrrl}\n\\toprule\n"
              "family & $P$ & $E$ & $W$ p50 & $W/(P{+}E)$ p50\\\\\n"
              "\\midrule\n")
    head_o = ("\\begin{tabular}{lllrlrl}\n\\toprule\n"
              "family & del sp$_{\\mathrm{e2e}}$ & "
              "add sp$_{\\mathrm{e2e}}$ & ord del $\\mu$s & "
              "del sp$_{\\mathrm{ord}}$ & ord add $\\mu$s & "
              "add sp$_{\\mathrm{ord}}$\\\\\n\\midrule\n")
    tail = "\n\\bottomrule\n\\end{tabular}\n"
    with open(os.path.join(outdir, "tab_classes_rows.tex"), "w") as f:
        f.write(head_c + "\n".join(lines_c) + tail)
    with open(os.path.join(outdir, "tab_headroom_rows.tex"), "w") as f:
        f.write(head_h + "\n".join(lines_h) + tail)
    with open(os.path.join(outdir, "tab_order_rows.tex"), "w") as f:
        f.write(head_o + "\n".join(lines_o) + tail)


# ═════════════════════════════════════════════════════════════════════════════
# Adversarial lower-bound instance (path with a toggled shortcut)
# ═════════════════════════════════════════════════════════════════════════════

def worker_adversarial(fam, n, seed, num_ops):
    """One fresh-process repeat; the path workload itself is deterministic."""
    if fam != "path" or n < 5 or num_ops < 1:
        raise ValueError("instability workload requires path, n >= 5 and positive rounds")
    succ0 = fam_path(n, seed)
    x, y = 2, n
    warm = _fresh(succ0)
    for i in range(num_ops):
        kind = "add" if i % 2 == 0 else "del"
        mutate(kind, x, y, warm[0], warm[1])
        maintain(kind, x, y, *warm)
    del warm
    gc.collect()
    succ, pred, eT, bi, br, bl, cert = _fresh(succ0)
    recs = []
    gc.collect()
    for i in range(num_ops):
        kind = "add" if i % 2 == 0 else "del"
        pos0 = dict(bi)
        mutate(kind, x, y, succ, pred)
        gc.disable()
        t0 = time.perf_counter_ns()
        maintain(kind, x, y, succ, pred, eT, bi, br, bl, cert)
        dt = (time.perf_counter_ns() - t0) / 1000
        gc.enable()
        moved = sum(1 for v in pos0 if pos0[v] != bi.get(v))
        recs.append(dict(kind=kind, dyn_us=dt, P=moved))
        _validate_state(succ, pred, eT, bi, br, bl, cert,
                        f"adversarial repeat {seed} round {i + 1}")
        assert moved >= n - 3
        gc.collect()
    return dict(n=n, rounds=num_ops, repeat=seed, recs=recs)


def exp_adversarial(n=2000, rounds=40, seeds=SEEDS):
    """Independent process repeats of the same shortcut-toggle workload.

    Repeat identifiers do not randomize the graph: the path and its edits
    are deterministic. Each process warms up the full sequence, then times
    a fresh state. The lower bound concerns moved explicit positions.
    """
    print(f"  adversarial path-with-shortcut n={n}, {len(seeds)} process repeats:")
    runs, recs = [], []
    for repeat in seeds:
        run = run_worker("path", n, repeat, "adv", rounds)
        dump_raw(f"path-n{n}", repeat, "adv", run)
        runs.append(run)
        recs.extend(dict(row, repeat=repeat) for row in run["recs"])
    os.makedirs(RAW_DIR, exist_ok=True)
    with gzip.open(os.path.join(RAW_DIR, "adversarial.json.gz"), "wt", encoding="ascii") as f:
        json.dump(dict(n=n, rounds=len(recs), rounds_per_repeat=rounds,
                       repeats=list(seeds), recs=recs, runs=runs), f)
    per_run = [pct([row["dyn_us"] for row in run["recs"]], .5) for run in runs]
    out = dict(n=n, rounds=len(recs), rounds_per_repeat=rounds, repeats=list(seeds),
               P_p50=pct([r["P"] for r in recs], .5),
               P_min=min(r["P"] for r in recs),
               dyn_us_p50=round(pct(per_run, .5), 1),
               dyn_us_per_run_medians=per_run,
               repetition_note="Ten fresh-process repeats of a deterministic workload; repeat IDs are not random graph seeds.")
    print(f"    moved positions p50={out['P_p50']}, min={out['P_min']} "
          f"(>= n-3 output distance), across-run median time={out['dyn_us_p50']} us")
    return out


# ═════════════════════════════════════════════════════════════════════════════
# Aggregator
# ═════════════════════════════════════════════════════════════════════════════

RAW_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "raw")


def dump_raw(key, seed, mode, rec):
    """Persist the COMPLETE per-operation worker record (artifact
    audit: the archive must contain raw data, not only run-level
    summaries) as compressed JSON under bfs/raw/."""
    os.makedirs(RAW_DIR, exist_ok=True)
    path = os.path.join(RAW_DIR, f"{key}-s{seed:02d}-{mode}.json.gz")
    with gzip.open(path, "wt", encoding="ascii") as f:
        json.dump(rec, f)


def run_worker(fam, n, seed, mode, num_ops):
    cmd = [sys.executable, os.path.abspath(__file__), "--worker",
           fam, str(n), str(seed), mode, str(num_ops)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"worker {fam} n={n} s={seed} {mode} failed:\n"
                           f"{r.stderr[-2000:]}")
    return json.loads(r.stdout.strip().splitlines()[-1])


def exp_families(sizes=(100, 300, 1000), seeds=SEEDS, num_ops=NUM_OPS):
    results = {}
    for fam in FAMILIES:
        fam_sizes = sizes if fam.startswith("er") else (300,)
        for n in fam_sizes:
            runs = []
            key = f"{fam}-n{n}"
            for seed in seeds:
                dyn = run_worker(fam, n, seed, "dyn", num_ops)
                reb = run_worker(fam, n, seed, "reb", num_ops)
                rord = run_worker(fam, n, seed, "rebord", num_ops)
                dump_raw(key, seed, "dyn", dyn)
                dump_raw(key, seed, "reb", reb)
                dump_raw(key, seed, "order", rord)
                runs.append(summarize_run(dyn, reb, rord))
            agg = aggregate_runs(runs)
            # dedicated memory workers (no instrumentation, no warm-up)
            memd, memr = [], []
            for s3 in seeds[:3]:
                d3 = run_worker(fam, n, s3, "dynmem", num_ops)
                r3 = run_worker(fam, n, s3, "rebmem", num_ops)
                dump_raw(key, s3, "dynmem", d3)
                dump_raw(key, s3, "rebmem", r3)
                memd.append(d3["peak_rss"])
                memr.append(r3["peak_rss"])
            agg["mem_rss_dyn"] = dict(median=pct(memd, .5), min=min(memd),
                                      max=max(memd))
            agg["mem_rss_reb"] = dict(median=pct(memr, .5), min=min(memr),
                                      max=max(memr))
            results[key] = dict(aggregate=agg, per_run=runs)
            sp = agg.get("del.speedup_p50", {})
            sa = agg.get("add.speedup_p50", {})
            so = agg.get("del.speedup_ord_p50", {})
            sao = agg.get("add.speedup_ord_p50", {})
            print(f"  {key:22s} runs={len(runs)} "
                  f"counts={agg['counts_total']} "
                  f"speedup med (del={sp.get('median')} "
                  f"ci={sp.get('ci95')}, add={sa.get('median')} "
                  f"ci={sa.get('ci95')}) "
                  f"vs order-only (del={so.get('median')}, "
                  f"add={sao.get('median')}) "
                  f"mem_ratio={agg.get('mem_ratio', {}).get('median')}")
    return results


def main():
    source_names = ("graph.py", "bfs/adjacency.py", "bfs/bfs_tree.py", "bfs/lex_cert.py",
                    "bfs/bfs_inc.py", "bfs/bfs_dec.py", "bfs/bfs_lex.py",
                    "bfs/bench_paper.py")
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    def source_hashes():
        hashes = {}
        for name in source_names:
            with open(os.path.join(repo_root, name), "rb") as source:
                hashes[name] = hashlib.sha256(source.read()).hexdigest()
        return hashes
    hashes = source_hashes()
    meta = dict(python=sys.version.split()[0],
                started_utc=datetime.now(timezone.utc).isoformat(),
                source_sha256=hashes,
                tree_representation="BFSTree: doubly linked child lists with vertex-to-node dictionaries",
                adjacency_representation="LinkedAdjacency: live doubly linked neighbors with vertex-to-node dictionaries",
                validation="correctness suites: every update; timing workers: every 100th; adversarial: every update outside timing",
                platform=platform.platform(),
                machine=platform.machine(),
                processor=platform.processor(),
                timer="time.perf_counter_ns",
                gc="controlled-construction protocol v2: automatic "
                   "cyclic collection DISABLED inside each timed core "
                   "region and re-enabled immediately after; explicit "
                   "gc.collect() outside the core timer after warm-up "
                   "and after every op (rebuild results destroyed + "
                   "collected outside the core timer); the per-op "
                   "reclamation duration is reported separately in the "
                   "end-to-end (e2e) figures, symmetrically for both "
                   "methods",
                stats="medians are statistics.median (conventional); "
                      "other quantiles are linear interpolation "
                      "between closest ranks at index q*(k-1); the "
                      "bootstrap resamples the same median",
                seeds=list(SEEDS), num_ops=NUM_OPS,
                protocol="separate fresh processes for dynamic vs "
                         "rebuild vs order-only over identical "
                         "precomputed op sequences; common graph "
                         "mutation untimed; full-sequence untimed "
                         "warm-up in ALL timing workers; one summary "
                         "per run; across-run medians with bootstrap "
                         "95% CIs; dedicated instrumentation-free "
                         "memory workers for peak RSS (3 seeds)",
                baseline_note="static-certificate rebuilds the full "
                              "equivalent state (order, tree, levels, "
                              "pivot tree); static-order reruns plain "
                              "LexBFS (order, tree, levels; no pivot "
                              "tree) and under-produces the maintained "
                              "state",
                raw_note="complete per-operation worker records are "
                         "dumped to bfs/raw/*.json.gz (one file per "
                         "family/size/seed/method, plus memory workers "
                         "and the adversarial rounds); paper_data5.json "
                         "holds the run-level summaries and aggregates "
                         "computed from them",
                mem_note="dedicated memory workers collect explicitly "
                         "after every op in BOTH methods (symmetric)",
                W_note="W is a primitive-operation proxy (pops + "
                       "fringe traversals + succ/pred scans + events); "
                       "it omits list construction, dictionary "
                       "operations and allocation",
                family_note="ktree-init / interval-init are directed-"
                            "update workloads initialized from "
                            "symmetrized chordal / interval graphs; "
                            "class membership is not preserved under "
                            "single-arc updates")
    print("Environment:", meta["platform"], "/", meta["processor"],
          "/ Python", meta["python"])
    print("\n== Families (mixed valid workload, per-class stats) ==")
    fams = exp_families()
    print("\n== Adversarial lower-bound instance ==")
    adv = exp_adversarial()
    if source_hashes() != hashes:
        raise RuntimeError("Benchmark sources changed during the run; refusing mixed-version summaries")
    meta["finished_utc"] = datetime.now(timezone.utc).isoformat()
    out = dict(meta=meta, families=fams, adversarial=adv)
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "paper_data5.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=2)
    emit_tables(fams, os.path.join(os.path.dirname(here), "bfs_paper"))
    print(f"\nSaved {path} + bfs_paper/tab_*_rows.tex + raw/*.json.gz")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--worker":
        fam, n, seed, mode, num_ops = (sys.argv[2], int(sys.argv[3]),
                                       int(sys.argv[4]), sys.argv[5],
                                       int(sys.argv[6]))
        res = {"dyn": worker_dyn, "reb": worker_reb,
               "rebord": worker_rebord, "dynmem": worker_dynmem,
               "rebmem": worker_rebmem, "adv": worker_adversarial}[mode](fam, n, seed, num_ops)
        print(json.dumps(res))
    else:
        main()
