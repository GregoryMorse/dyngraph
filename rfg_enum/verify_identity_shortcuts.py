"""Check scheduling shortcuts against the unchanged equivariant recurrences."""
from pathlib import Path
import json
import os
import sys

root = Path(__file__).resolve().parent
if root.name == "rfg_enum":
    root = root.parent
sys.path.insert(0, str(root))
from rfg_enum import core
from rfg_enum.bfile_campaign import configure_exact_shortcuts

profiles = [(1,) * n for n in range(12)] + [(2,), (1, 2), (2, 2), (1, 1, 2), (3,), (1, 3), (2, 3)]
names = ("_eq_S", "_eq_R", "_eq_W", "_eq_R2", "_eq_S2")
expected = {(name, profile): getattr(core, name)(profile) for name in names for profile in profiles}
configure_exact_shortcuts(4, True)
core._red_eq_state = {name: {} for name in core._red_eq_state}
for (name, profile), value in expected.items():
    actual = getattr(core, name)(profile)
    assert actual == value, (name, profile, actual, value)
data = json.loads((root / "rfg_enum/sequence_data.json").read_text())["families"]
for p in core.OEIS_PROPOSALS:
    if p.get("program_family") == "unlabeled_reducible":
        for n in range(1, 12):
            assert p["fn"](n) == data[p["key"]]["terms"][n - 1], (p["key"], n)
print(f"PASS: {len(expected)} identity/nonidentity fixed-profile controls and 88 published-family prefix controls", flush=True)
