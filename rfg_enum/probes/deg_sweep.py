"""Parallel sweep of degree-refined s-core tables.

Usage: python deg_sweep.py <size> [<size> ...]
For each size c, computes count_labeled_s_core_degrees(c, s) for s = 2..c
in parallel worker processes.  Each worker dumps its degree table plus any
NEWLY computed plain/refined assembly tables to per-task JSONs in ./degtabs;
run merge_tabs.py afterwards to fold everything into the rfg_enum JSON
caches so later runs (and other workers) reuse them.
"""
import sys, os, json, time
import multiprocessing as mp

REPO = r"d:\Source\Repos\dyngraph"
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "degtabs")


def work(task):
    c, s = task
    sys.path.insert(0, REPO)
    sys.setrecursionlimit(100000)
    from rfg_enum import core as C
    # snapshot which assembly configs came from disk so we only dump new ones
    C._ff_asm(0, 1, 0, 0)          # force disk load of plain tables
    plain0 = set(C._ff_state["asm"])
    C._ffd_disk()                  # force disk load of refined tables
    refined0 = set(C._ffd_disk())
    t0 = time.time()
    tab = C.count_labeled_s_core_degrees(c, s)
    dt = time.time() - t0
    with open(os.path.join(OUT, "deg_%d_%d.json" % (c, s)), "w") as fh:
        json.dump({repr(k): v for k, v in tab.items()}, fh)
    newplain = {k: v for k, v in C._ff_state["asm"].items()
                if k not in plain0}
    if newplain:
        with open(os.path.join(OUT, "asm_%d_%d.json" % (c, s)), "w") as fh:
            json.dump({",".join(map(str, k)):
                       {",".join(map(str, k2)): v2 for k2, v2 in t.items()}
                       for k, t in newplain.items()}, fh)
    newref = {}
    for k in C._ff_state:
        if isinstance(k, tuple) and k and k[0] == "dasm" and \
           k[1:] not in refined0:
            newref[k[1:]] = C._ff_state[k]
    if newref:
        with open(os.path.join(OUT, "dasm_%d_%d.json" % (c, s)), "w") as fh:
            json.dump({",".join(map(str, k)):
                       {repr(k2): v2 for k2, v2 in t.items()}
                       for k, t in newref.items()}, fh)
    return (c, s, dt, len(tab), sum(tab.values()))


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    sizes = [int(a) for a in sys.argv[1:]]
    tasks = [(c, s) for c in sizes for s in range(2, c + 1)]
    # skip tasks already dumped
    tasks = [t for t in tasks if not os.path.exists(
        os.path.join(OUT, "deg_%d_%d.json" % t))]
    print("tasks:", tasks, flush=True)
    nproc = min(len(tasks), 24) or 1
    with mp.Pool(nproc) as pool:
        for c, s, dt, nk, tot in pool.imap_unordered(work, tasks):
            print("deg(%d,%d)  %7.1fs  keys=%d  total=%d"
                  % (c, s, dt, nk, tot), flush=True)
    print("SWEEP-DONE", flush=True)
