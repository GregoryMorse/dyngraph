"""python -I sccreach/tools/errata_set.py ID STATUS [theorem ...]  -- set erratum status and Lean evidence names."""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
eid, status, thms = sys.argv[1], sys.argv[2], sys.argv[3:]
d = json.loads((ROOT / "errata/errata.json").read_text(encoding="utf-8"))
assert status in d["status_values"], d["status_values"]
for e in d["errata"]:
    if e["id"] == eid:
        e["status"] = status
        if thms:
            e["evidence"]["lean"] = sorted(set(e["evidence"].get("lean", [])) | set(thms))
        if "R" not in "".join(e["evidence"].get("rounds", [])):
            pass
(ROOT / "errata/errata.json").write_text(json.dumps(d, indent=2, ensure_ascii=False), encoding="utf-8")
print("ok", eid, status)
