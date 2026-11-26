"""Review the independently checked mathematical source-domain PROGRAM port.

This checks the pinned Python AST, every function binding and its audited Lean
interfaces. It neither compiles Lean nor certifies the CPython interpreter.
"""
from __future__ import annotations

from rfg_enum.formal_evidence import audited_declarations

import ast
import hashlib
import json
from pathlib import Path
import re

from rfg_enum.oeis_entry_proofs import file_digest, verified_function_fingerprint


SOURCE_SHA256 = "e9a222178dc5be849b7df0e4d77ee4a5d2488d83a4446c659491d6366ffda7ce"
PUBLIC_API = frozenset({
    "count_labeled_election_exact", "count_labeled_strong_two_valid",
    "count_labeled_strong_valid_headers", "count_labeled_selfcores",
    "count_labeled_flat_marked", "valid_header_sequence",
})
REQUIREMENTS = frozenset({
    "entire_literal_source", "original_physical_populations",
    "complete_source_native_cache", "entire_public_API", "one_shared_runtime",
    "prerequisites_imports", "representation",
})


def _binding_digest(value) -> str:
    # Exact protocol used by the independently checkpointed FR713 reviewer.
    data = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    return hashlib.sha256(data).hexdigest()


def verified_valid_header_program(formal: Path, marker: dict, report: dict) -> dict | None:
    certificate_path = formal / "VALID_HEADER_PROGRAM_CERTIFICATE.json"
    if not certificate_path.exists():
        return None
    manifest = json.loads((formal / marker["evidence"] / "source_manifest.json").read_text(encoding="utf-8-sig"))
    assert report["success"] and report["phase"] == "complete" and report["actual_exit"] == 0
    assert all(report["axiom_audit"][key] == 0 for key in ("unexpected_axioms", "missing", "extra", "duplicates"))
    assert file_digest(formal / marker["evidence"] / "report.json") == marker["report_sha256"]
    assert marker["toolchain"] == report["toolchain"] == "leanprover/lean4:v4.35.0-rc3"
    for name in (certificate_path.name, "VALID_HEADER_PROGRAM_AUDIT.json"):
        assert file_digest(formal / name) == manifest["enum_paper/formal/" + name], name
    certificate = json.loads(certificate_path.read_text())
    if certificate["whole_program_gate"] != "closed_mathematical_source_domain_PROGRAM":
        return None
    assert certificate["status"] == "independently_checkpointed_complete_mathematical_source_domain_PROGRAM"
    assert certificate["program"] == "valid_header_elections"
    assert certificate["source_sha256"] == SOURCE_SHA256
    assert re.fullmatch(r"[0-9a-f]{40}", certificate["source_certificate_checkpoint"])
    assert certificate["retained_gates"]["independent_Stop_candidate_verification"] == (
        "passed_at_" + certificate["source_certificate_checkpoint"])
    source = formal.parents[1] / "rfg_enum/valid_header_elections.py"
    assert file_digest(source) == SOURCE_SHA256, "Reviewed PROGRAM source changed"
    tree = ast.parse(source.read_text(encoding="utf-8"))
    definitions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    assert len(definitions) == 50
    review = json.loads((formal / "VALID_HEADER_PROGRAM_AUDIT.json").read_text())
    assert review["reference_file_sha256"] == SOURCE_SHA256
    rows = review["source_functions"]
    assert len(rows) == len({row["name"] for row in rows}) == 50
    assert {row["name"] for row in rows} == set(definitions)
    assert _binding_digest([row["native_binding"] for row in rows]) == certificate["function_native_binding_snapshot_sha256"]
    audit = formal / marker["evidence"] / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit)
    references = set()

    def interfaces(names):
        assert names and len(names) == len(set(names)), "Empty or repeated proof bindings"
        for name in names:
            qualified = name if name.startswith("ReducibleFlow.Formal.") else "ReducibleFlow.Formal." + name
            assert qualified in audited, ("Unaudited PROGRAM interface", qualified)
            references.add(qualified)

    top = certificate["top_level_functions"]
    assert len(top) == len({row["name"] for row in top}) == 50
    assert {row["name"] for row in top} == set(definitions)
    for record in top:
        node = definitions[record["name"]]
        verified_function_fingerprint("valid-header PROGRAM", node, record)
        assert (node.lineno, node.end_lineno) == (record["line"], record["end"])
        index = next(i for i, row in enumerate(rows) if row["name"] == node.name)
        row = rows[index]
        assert row["ast_sha256"] == record["ast_sha256"]
        assert record["binding"] == f"VALID_HEADER_PROGRAM_AUDIT.json#/source_functions/{index}/native_binding"
        binding = row["native_binding"]
        assert _binding_digest(binding) == record["binding_sha256"]
        assert binding["native_definition"] and binding["domain"] and binding["reviewed_source_branches"]
        interfaces(binding["kernel_interfaces"])
    module = certificate["kernel_module"].removesuffix(".lean")
    assert certificate["kernel_module_sha256"] == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
    nested = {(parent, node.name): node for parent, definition in definitions.items()
              for node in ast.walk(definition) if isinstance(node, ast.FunctionDef) and node is not definition}
    assert len(nested) == 10
    bindings = certificate["nested_function_bindings"]
    assert len(bindings) == len({(row["parent"], row["name"]) for row in bindings}) == 10
    assert {(row["parent"], row["name"]) for row in bindings} == set(nested)
    for row in bindings:
        node = nested[row["parent"], row["name"]]
        verified_function_fingerprint("valid-header nested PROGRAM", node, row)
        assert (node.lineno, node.end_lineno) == (row["line"], row["end"])
        assert row["native_definition"] in audited and row["domain"] and row["reviewed_source_clauses"]
        interfaces(row["kernel_interfaces"])
    api = certificate["public_API"]
    assert len(api) == len({row["name"] for row in api}) == 6
    assert {row["name"] for row in api} == PUBLIC_API
    for row in api:
        node = definitions[row["name"]]
        verified_function_fingerprint("valid-header public API", node, row)
        assert row["arguments"] == [arg.arg for arg in node.args.args]
        assert row["defaults"] == [ast.unparse(default) for default in node.args.defaults]
    requirements = certificate["requirement_review"]
    assert len(requirements) == len({row["requirement"] for row in requirements}) == 7
    assert {row["requirement"] for row in requirements} == REQUIREMENTS
    for row in requirements:
        assert row["scope_and_evidence"]
        interfaces(row["interfaces"])
    for imported in certificate["imported_alias_review"]["source_inputs"]:
        assert file_digest(source.parent / (imported["module"] + ".py")) == imported["reference_file_sha256"]
    assert certificate["original_scope"]["rows"] == 74
    return {
        "status": "independently_verified_whole_mathematical_port",
        "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
        "source_certificate_checkpoint": certificate["source_certificate_checkpoint"],
        "certificate_sha256": file_digest(certificate_path), "standalone_source_sha256": SOURCE_SHA256,
        "top_level_functions_verified": 50, "nested_functions_bound": 10,
        "public_APIs_verified": sorted(PUBLIC_API), "requirements_verified": sorted(REQUIREMENTS),
        "audited_interfaces": sorted(references), "whole_mathematical_program_verified": True,
        "cpython_interpreter_certificate": False,
        "scope": certificate["scope"], "limitations": certificate["limitations"],
        "original_manuscript_and_other_PROGRAM_release_gates_closed": False,
    }
