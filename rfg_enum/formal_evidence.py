"""Bind frozen OEIS reviews to the current, kernel-verified module-system port.

Certificate source hashes describe their historical review inputs. They are
not advertised as byte hashes of the migrated modules. This adapter checks
the exact original-to-port provenance AND the current complete verified
source closure before resolving a historical Lean input. No old proof tree,
compiled cache, or Git history is needed at runtime.
"""
from __future__ import annotations

from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
from .formal_source_layout import historical_comparison_source
from .formal_build_provenance import CONFIGS, verified_build_configuration

FORMAL = Path(__file__).resolve().parent / "formal"


def content_digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


@lru_cache(maxsize=1)
def verified_port() -> dict:
    root = FORMAL
    port = json.loads((root / "PORT_MANIFEST.json").read_text(encoding="utf-8"))
    dev = root / "development/whole-paper-interface"
    kernel = json.loads((dev / "CURRENT_KERNEL_REPORT.json").read_text())
    comparison = json.loads((dev / "CURRENT_COMPARATOR_REPORT.json").read_text())
    assert kernel["success"] and comparison["success"]
    assert kernel["finished"] <= comparison["started"] < comparison["finished"]
    assert comparison["official_CLI"] and comparison["bundled_NanoDa_required"]
    assert all(command["exit_code"] == 0 for command in comparison["commands"])
    actual = kernel["complete_actual_axiom_audit"]
    assert actual["unexpected_axioms"] == actual["semantic_proof_names_missing"] == 0
    assert actual["semantic_proof_names"] == 9399
    build_configuration = verified_build_configuration(root, port["generated_sha256"])
    for name, expected in port["generated_sha256"].items():
        path = root / "evidence/port_config" / (name + ".txt") if name in CONFIGS else root / name
        assert content_digest(path) == expected, (name, "Changed port input")
    for name, expected in kernel["source_hashes"].items():
        path = dev / "Solution.lean" if name == "Solution" else root / (name + ".lean")
        assert content_digest(path) == expected, (name, "Changed kernel input")
    for name, expected in comparison["fresh_dependency_hashes"].items():
        assert kernel["source_hashes"][name] == expected, name
    for name, expected in comparison["sources"].items():
        local = {"scripts/ChallengeDataHoleCheck.lean": "ChallengeDataHoleCheck.lean"}.get(name, name)
        historical_comparison_source(dev, local, expected)
    baseline = root / "verified_checkpoint/report.json"
    assert content_digest(baseline) == port["original_report_sha256"]
    original = json.loads(baseline.read_text(encoding="utf-8-sig"))
    assert set(original["source_sha256"]) == set(port["source_mapping"]) | {"Audit"}
    for name, mapping in port["source_mapping"].items():
        assert mapping["original_sha256"] == original["source_sha256"][name], name
        assert mapping["parts"] and all(part in kernel["source_hashes"] for part in mapping["parts"])
    receipt = json.loads((root / "RELOCATION.json").read_text())
    reconciliation_path = root / "evidence/MIGRATED_NAME_RECONCILIATION.json"
    assert content_digest(reconciliation_path) == receipt["name_reconciliation_sha256"]
    reconciliation = json.loads(reconciliation_path.read_text())
    assert reconciliation["no_parent_substitution_or_dummy_alias"] and not reconciliation["ambiguous"]
    mapped = {row["original_selector"] for row in reconciliation["mapping"]}
    assert len(mapped) == len(reconciliation["mapping"]) == 92486
    assert mapped <= set(port["original_public_audit_names"])
    assert all(set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
               for row in reconciliation["mapping"])
    return {"port": port, "kernel": kernel, "comparison": comparison,
            "build_configuration_provenance": build_configuration,
            "development_statement_split_pending_reverification": (dev/'SOURCE_SPLIT.json').exists(),
            "mapped_original_declarations": mapped, "original": original}


def certificate_input_digest(path: Path) -> str:
    """Hash a real input, or resolve a frozen Lean input through checked lineage."""
    if path.parent == FORMAL and path.suffix == ".lean":
        data = verified_port()
        if path.name in {"Audit.lean", "lakefile.lean"}:
            return content_digest(FORMAL / "evidence/legacy_config" / (path.name + ".txt"))
        name = path.stem
        mapping = data["port"]["source_mapping"][name]
        for part in mapping["parts"]:
            assert content_digest(FORMAL / (part + ".lean")) == data["kernel"]["source_hashes"][part]
        return mapping["original_sha256"]
    return content_digest(path)


def audited_declarations(formal: Path, listing: Path) -> set[str]:
    """Return only legacy names with explicit current declaration counterparts."""
    assert formal == FORMAL
    data = verified_port()
    assert content_digest(listing) == data["original"]["audit_source_sha256"]
    names = set(re.findall(r"^#print axioms ([\w.]+)$", listing.read_text(), re.M))
    assert names == set(data["port"]["original_public_audit_names"])
    return names & data["mapped_original_declarations"]


def validate_legacy_checkpoint(formal: Path, report: dict) -> None:
    assert formal == FORMAL
    data = verified_port()
    assert report == data["original"]
    for name, expected in report["metadata_sha256"].items():
        assert certificate_input_digest(formal / name) == expected, name


def migration_summary() -> dict:
    data = verified_port()
    root = FORMAL / "development/whole-paper-interface"
    return {"formal_path": "rfg_enum/formal", "proof_modules": data["kernel"]["modules"],
            "kernel_report_sha256": content_digest(root / "CURRENT_KERNEL_REPORT.json"),
            "comparator_report_sha256": content_digest(root / "CURRENT_COMPARATOR_REPORT.json"),
            "port_manifest_sha256": content_digest(FORMAL / "PORT_MANIFEST.json"),
            "exact_current_source_closure_checked": True,
            "build_configuration_provenance": data["build_configuration_provenance"],
            "source_closure_scope": "Unchanged mathematical proof library; development comparison input is reconstructed from authenticated source parts.",
            "development_statement_split_pending_reverification": data["development_statement_split_pending_reverification"],
            "comparison_receipt_binds_reconstructed_flat_statement": data["development_statement_split_pending_reverification"],
            "historical_source_hash_fields_are_not_migrated_file_hashes": True,
            "unmapped_compiler_auxiliaries_not_promoted": True}
