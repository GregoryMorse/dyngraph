"""Accept the seventeen additional named graph/native/offset certificates.

The independent current build, exact source hashes and complete declaration
audit determine acceptance, not historical pre-Stop status strings. Unrelated
OEIS interpretations and other authors' published programs are not certified.
"""
from __future__ import annotations

from rfg_enum.formal_evidence import audited_declarations

import hashlib
import json
from pathlib import Path
import re

from rfg_enum.oeis_entry_proofs import file_digest

AUDITS = (
    "OEIS_OPTIONAL_DIGRAPH_ADAPTER_AUDIT.json",
    "OEIS_OPTIONAL_DAG_MARGINAL_ADAPTER_AUDIT.json",
    "OEIS_OPTIONAL_DAG_INDEGREE_ADAPTER_AUDIT.json",
    "OEIS_OPTIONAL_UNLABELED_DAG_ADAPTER_AUDIT.json",
)


def verified_related_certificates(formal: Path, marker: dict, report: dict, backlog: dict) -> dict:
    evidence = formal / marker["evidence"]
    manifest = json.loads((evidence / "source_manifest.json").read_text(encoding="utf-8-sig"))
    receipt = json.loads((evidence / "receipt.json").read_text(encoding="utf-8-sig"))
    assert receipt["status"] == "verified" and receipt["commit"] == receipt["verified_commit"] == marker["commit"]
    assert hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest() == receipt["source_manifest_sha256"]
    assert file_digest(evidence / "report.json") == marker["report_sha256"]
    assert report["success"] and report["phase"] == "complete" and report["actual_exit"] == 0
    assert all(report["axiom_audit"][k] == 0 for k in ("unexpected_axioms", "missing", "extra", "duplicates"))
    audit_path = evidence / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit_path) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit_path)
    expected = {row["id"]: row for group in backlog["candidate_groups"] for row in group["entries"]}
    assert len(expected) == 17
    result = {}

    def document(name):
        assert Path(name).name == name and name.endswith(".json")
        assert file_digest(formal / name) == manifest["enum_paper/formal/" + name], (name, "Unverified metadata")
        return json.loads((formal / name).read_text())

    for filename in AUDITS:
        audit = document(filename)
        module = audit["module"]
        assert Path(module).name == module and module.endswith(".lean")
        assert file_digest(formal / module) == audit["module_sha256"] == report["source_sha256"][Path(module).stem]
        metadata = document(audit["metadata"])
        assert file_digest(formal / audit["metadata"]) == audit["metadata_sha256"]
        meta = {row["id"]: row for row in metadata.get("entries", [metadata])}
        for row in audit.get("entries", [audit.get("entry")]):
            aid = row["id"]
            assert aid in expected and aid not in result
            source = meta[aid]
            offset = int(str(row.get("offset_index", row["offset"])).split(",")[0])
            source_offset = int(str(source.get("offset_index", source["offset"])).split(",")[0])
            assert offset == source_offset == expected[aid]["offset"], (aid, "Unreviewed offset")
            assert row["entry"] == "ReducibleFlow.Formal." + aid + "EntryNumber"
            assert row["native"] == "ReducibleFlow.Formal." + aid + "Native"
            refs = set(row["proofs"])
            assert refs and all(re.fullmatch(r"ReducibleFlow\.Formal\.[A-Za-z0-9_]+", ref) for ref in refs)
            assert refs <= audited, (aid, "Missing audited theorem", refs - audited)
            for field in ("family", "entry", "native", "table", "cached_native", "raw_native", "cache_query", "cache_history", "selector"):
                value = row.get(field)
                if isinstance(value, str) and value.startswith("ReducibleFlow.Formal."):
                    assert value in audited, (aid, field, "Unaudited interface")
            if source.get("normalized_selected_records"):
                assert hashlib.sha256(source["normalized_selected_records"].encode()).hexdigest() == source["selected_records_sha256"]
            result[aid] = {
                "status": "independently_verified_exact_graph_native_offset_interface",
                "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
                "interpretation": expected[aid]["interpretation"], "offset": offset,
                "entry": row["entry"], "native": row["native"], "proofs": sorted(refs),
                "source_module": module, "source_sha256": audit["module_sha256"],
                "audit": filename, "audit_sha256": file_digest(formal / filename),
                "metadata": audit["metadata"], "metadata_sha256": audit["metadata_sha256"],
                "scope": "Named graph interpretation and native/cache/offset interfaces only; not unrelated interpretations or external programs.",
            }
    assert set(result) == set(expected), ("Incomplete related sequence coverage", set(expected) - set(result))
    return result
