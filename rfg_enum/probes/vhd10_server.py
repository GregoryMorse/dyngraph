"""n=10 distribution on the big-memory server (serial, checkpointed).

Serial because the expensive tables (marked-closed levels, assembly
buckets) are SHARED across the eight roots via in-process memoization:
one process does the heavy work once; a pool would recompute it per
worker and multiply the ~30GB c=9 bucket dict.  Order s=9 down to 2
(cheapest first) so per-root scaling is visible early.  Each finished
root is checkpointed to vhd10_partial.json.
"""
import sys, time, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rfg_enum.core as C

N = 10
CKPT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                    "vhd10_partial.json")
res = {}
if os.path.exists(CKPT):
    res = {int(k): int(v) for k, v in json.load(open(CKPT)).items()}
    print("resumed:", sorted(res), flush=True)

for s in range(N - 1, 1, -1):
    if s in res:
        continue
    t0 = time.time()
    v = C.count_labeled_strong_s_valid(N, s)
    res[s] = v
    json.dump({str(k): str(v) for k, v in res.items()}, open(CKPT, "w"))
    print(f"R_{s}({N}) = {v}  [{time.time()-t0:.0f}s]", flush=True)

vals = [res[s] for s in range(2, N)]
print("R_2..R_9(10):", vals, flush=True)
print("VHD10-DONE", flush=True)
