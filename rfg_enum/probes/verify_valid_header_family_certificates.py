"""Offline exact-interface checks; no counting, compiler, or remote jobs."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from rfg_enum.core import OEIS_PROPOSALS
from rfg_enum.oeis_valid_header_proofs import REVIEWED_ASSIGNMENTS, REVIEWED_FAMILIES, verified_valid_header_family_certificates
from rfg_enum.oeis_valid_header_program_proofs import verified_valid_header_program

formal = REPO / "rfg_enum/formal"
marker = json.loads((formal / "REMOTE_CHECKPOINT.json").read_text(encoding="utf-8-sig"))
report = json.loads((formal / marker["evidence"] / "report.json").read_text(encoding="utf-8-sig"))
ledger = json.loads((REPO / "rfg_enum/oeis_proof_ledger.json").read_text())
certificates = verified_valid_header_family_certificates(formal, marker, report, OEIS_PROPOSALS)
assert set(certificates) == set(REVIEWED_FAMILIES) | {"labeled_reducible_selfcores"} and len(certificates) == 6
for key, certificate in certificates.items():
    assert ledger["families"][key]["entry_certificate"] == certificate
    assert certificate["oeis_id"] == REVIEWED_ASSIGNMENTS.get(key, {}).get("oeis_id")
    assert not certificate["cpython_interpreter_certificate"]
    assert certificate["whole_valid_header_program_verified"]
    assert certificate["selfcore_certificate_claimed"] == (key == "labeled_reducible_selfcores")
assert ledger["families"]["labeled_reducible_selfcores"]["fully_lean_verified_native_entry"]
assert ledger["original_manuscript_ledger"] == report["ledger"] == marker["ledger"]
assert ledger["summary"]["assigned_exact_entry_certificates_verified"] == 29
assert ledger["summary"]["public_exact_entry_certificates_verified"] == 26
assert not ledger["valid_header_family_progress"]["submission_family_held_until_complete"]
assert ledger["valid_header_family_progress"]["whole_program_verified"]
program = verified_valid_header_program(formal, marker, report)
assert program == ledger["standalone_valid_header_whole_mathematical_program"]
assert program["top_level_functions_verified"] == 50 and program["nested_functions_bound"] == 10
assert not program["cpython_interpreter_certificate"]
assert not program["original_manuscript_and_other_PROGRAM_release_gates_closed"]

def rejected(proposals):
    try:
        verified_valid_header_family_certificates(formal, marker, report, proposals)
    except AssertionError:
        return
    raise AssertionError("Damaged exact valid-header interface was accepted")

for field, value in (("offset", 1), ("oeis_id", "A499999"), ("name", "Elected instead of fixed roots")):
    damaged = copy.deepcopy(OEIS_PROPOSALS)
    next(p for p in damaged if p["key"] == "labeled_strong_two_valid_headers")[field] = value
    rejected(damaged)
    damaged = copy.deepcopy(OEIS_PROPOSALS)
    next(p for p in damaged if p["key"] == "labeled_reducible_selfcores")[field] = value
    rejected(damaged)

for key in REVIEWED_ASSIGNMENTS:
    for field, value in (("offset", 0), ("oeis_id", "A499999"), ("name", "Number of graph/root pairs.")):
        damaged = copy.deepcopy(OEIS_PROPOSALS)
        next(p for p in damaged if p["key"] == key)[field] = value
        rejected(damaged)

original_read = Path.read_text
for key, theorem in (
    ("labeled_strong_two_valid_headers", "oeis_strong_two_core_public_callback_equivalence"),
    ("labeled_strong_no_valid_header", "oeis_strong_no_raw_empty_boundary"),
    ("labeled_reducible_digraphs_some", "oeis_labeled_election_literal_count"),
    ("labeled_reducible_selfcores", "selfcore_source_actual_ALL_orders_native_literal_graph_export")):
    def missing_clause(path, *args, **kwargs):
        value = original_read(path, *args, **kwargs)
        if path == formal / "OEIS_EXTENSION_LEDGER.json":
            registry = json.loads(value)
            registry["exact_unassigned_family_certificates"][key]["all_order_positive_theorems"].remove(theorem)
            return json.dumps(registry)
        return value
    with patch.object(Path, "read_text", missing_clause):
        rejected(OEIS_PROPOSALS)

def wrong_mode(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == formal / "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        registry["exact_unassigned_family_certificates"]["labeled_reducible_digraphs_every"]["mode_argument"] = "some"
        return json.dumps(registry)
    return value

with patch.object(Path, "read_text", wrong_mode):
    rejected(OEIS_PROPOSALS)

for field in ("top_level_functions", "nested_function_bindings", "public_API", "requirement_review"):
    def missing_program_binding(path, *args, **kwargs):
        value = original_read(path, *args, **kwargs)
        if path == formal / "VALID_HEADER_PROGRAM_CERTIFICATE.json":
            certificate = json.loads(value)
            certificate[field] = certificate[field][:-1]
            return json.dumps(certificate)
        return value
    with patch.object(Path, "read_text", missing_program_binding):
        rejected(OEIS_PROPOSALS)
print("PASS six exact literal/count/native/core/selector interfaces; offsets, TWO adapter, NO boundary, selfcore physical roots/export and election mode rejection controls.")
print("PASS complete mathematical PROGRAM: all 50/10 functions, six APIs and seven requirement groups; missing-binding controls rejected. No interpreter or full-manuscript claim; 29 assigned and 26 published interfaces preserved.")
