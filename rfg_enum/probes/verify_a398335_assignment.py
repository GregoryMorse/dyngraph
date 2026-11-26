"""Check A398335's reviewed published binding; no counting or Lean jobs."""
from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from rfg_enum import core
from rfg_enum.build_oeis_programs import _sync_sequence_metadata
from rfg_enum.oeis_entry_proofs import verified_unassigned_family_certificates

expected = [1, 1, 9, 265, 21777, 4577041, 2335257369, 2796055641625,
            7674071881834017, 47458513742572814881, 652684936920938219842089,
            19754811343543717426869042985, 1304786416457646185590434052537137,
            186740040464266505875682350222124589361]
proposal = next(p for p in core.OEIS_PROPOSALS if p["key"] == "labeled_flat_strong")
assert proposal["oeis_id"] == "A398335"
assert proposal["oeis_status"] == proposal["oeis_draft_status"] == "approved"
assert proposal["offset"] == 1
assert proposal["name"] == (
    "Number of strongly connected digraphs on n labeled nodes that are acyclic after deleting node 1.")
data_path = REPO / "rfg_enum/sequence_data.json"
before = json.loads(data_path.read_text())
assert before["families"]["labeled_flat_strong"]["terms"][:14] == expected
_sync_sequence_metadata()
after = json.loads(data_path.read_text())
for key, old in before["families"].items():
    new = after["families"][key]
    for field in old.keys() | new.keys():
        if field in {"oeis_status", "oeis_draft_status", "oeis_draft_reviewer", "oeis_pending_edit"}:
            continue
        if key == "labeled_flat_strong" and field in {"oeis_id", "joeis_status"}:
            assert new.get(field) == {"oeis_id": "A398335", "joeis_status": "implemented"}[field]
            continue
        assert old.get(field) == new.get(field), (key, field)
assert after["families"]["labeled_flat_strong"]["oeis_id"] == "A398335"

ledger = json.loads((REPO / "rfg_enum/oeis_proof_ledger.json").read_text())
row = ledger["families"]["labeled_flat_strong"]
assert row["oeis_id"] == "A398335" and row["draft_status"] == "approved"
assert row["public_authorship_confirmed"] and row["fully_lean_verified_native_entry"]
assert row["entry_certificate"]["oeis_id"] == "A398335"
assert core.oeis_catalogue_issues() == []
assert core.oeis_formal_status("labeled_flat_strong").startswith("exact entry/")

formal = REPO / "rfg_enum/formal"
marker = json.loads((formal / "REMOTE_CHECKPOINT.json").read_text(encoding="utf-8-sig"))
report = json.loads((formal / marker["evidence"] / "report.json").read_text(encoding="utf-8-sig"))
port = ledger["standalone_everywhere_mathematical_program"]
certificate = verified_unassigned_family_certificates(formal, marker, report, core.OEIS_PROPOSALS, port)
assert certificate["labeled_flat_strong"]["oeis_id"] == "A398335"
bad = copy.deepcopy(core.OEIS_PROPOSALS)
next(p for p in bad if p["key"] == "labeled_flat_strong")["oeis_id"] = "A398336"
try:
    verified_unassigned_family_certificates(formal, marker, report, bad, port)
except AssertionError:
    pass
else:
    raise AssertionError("Unreviewed allocated-number substitution was accepted")

# Counter fingerprints are checked by the frozen certificate above; no .lake snapshot is required.
print("PASS published A398335; exact NAME/offset and all14 supplied DATA terms match.")
print("PASS existing family proof bound to actual allocated ID; unknown ID substitution rejected.")
print("PASS A398335 publication metadata is synchronized without changing cached terms or offsets.")
