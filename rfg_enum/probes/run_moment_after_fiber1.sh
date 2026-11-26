#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."

wait_pid="${1:?usage: run_moment_after_fiber1.sh WAIT_PID S [LIMIT_KIB]}"
s="${2:?usage: run_moment_after_fiber1.sh WAIT_PID S [LIMIT_KIB]}"
limit_kib="${3:-60000000}"
fiber_log="${4:-fiber1q_n10_s3.log}"

while kill -0 "$wait_pid" 2>/dev/null; do
    sleep 30
done

if ! grep -q '"event": "result"' "$fiber_log"; then
    echo "fiber1 prerequisite did not produce an exact result" >&2
    exit 1
fi

# The prerequisite is exactly the previously dominant c=10, one-free-label
# fiber sum for s=3.  Seed that stratum into the durable R3 checkpoint so the
# full moment does not recompute the same frontier a second time.
python3 - "$s" "$fiber_log" <<'PY'
import json
import math
import os
import sys

n = 11
s = int(sys.argv[1])
fiber_log = sys.argv[2]
with open(fiber_log, encoding="utf-8") as fh:
    row = None
    for line in fh:
        if not line.startswith("{"):
            continue
        try:
            parsed = json.loads(line)
        except json.JSONDecodeError:
            continue
        if parsed.get("event") == "result":
            row = parsed
            break
if row is None:
    raise RuntimeError("exact fiber result missing")
assert row["n"] == 10 and row["s"] == s
path = f"vhd11_s{s}.checkpoint.json"
if os.path.exists(path):
    with open(path, encoding="utf-8") as fh:
        checkpoint = json.load(fh)
else:
    checkpoint = {"n": n, "s": s, "strata": {}}
assert checkpoint["n"] == n and checkpoint["s"] == s
checkpoint["strata"]["10"] = str(
    math.comb(n - s, 10 - s) * int(row["value"])
)
tmp = path + ".tmp"
with open(tmp, "w", encoding="utf-8") as fh:
    json.dump(checkpoint, fh, indent=2, sort_keys=True)
    fh.write("\n")
os.replace(tmp, path)
PY

ulimit -v "$limit_kib"
exec /usr/bin/time -v python3 -u -B rfg_enum/probes/vhd11_moment.py \
    --s "$s" --checkpoint "vhd11_s${s}.checkpoint.json"
