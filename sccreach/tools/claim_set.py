"""python -I sccreach/tools/claim_set.py STATUS ID[,ID...] [theorem ...]  -- set claim status and Lean evidence names."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
status, ids, thms = sys.argv[1], sys.argv[2].split(","), sys.argv[3:]
d = json.loads((ROOT / "claims.json").read_text(encoding="utf-8"))
ok = set(d["terminal_status_values"]) | {"open", "in-progress"}
assert status in ok, (status, ok)
byid = {c["id"]: c for c in d["claims"]}
for i in ids:
    c = byid[i]
    c["status"] = status
    if thms:
        c["lean"] = sorted(set(c.get("lean", [])) | set(thms))
(ROOT / "claims.json").write_text(json.dumps(d, indent=2, ensure_ascii=False), encoding="utf-8")
print("ok", ids, status)
