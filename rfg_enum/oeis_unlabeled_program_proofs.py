"""Accept reviewed unlabeled PROGRAM ports, then bind their six OEIS exports.

This checks existing kernel evidence and unchanged mathematical Python source;
it neither runs Lean nor certifies the CPython interpreter or package loader.
"""
from __future__ import annotations

from rfg_enum.formal_evidence import audited_declarations

import ast
import hashlib
import json
from pathlib import Path
import re

from rfg_enum.oeis_entry_proofs import (
    file_digest, normalized_function_dumps, verified_function_fingerprint,
)


FAMILIES = {
    "unlabeled_reducible_digraphs_some": "some",
    "unlabeled_reducible_digraphs_every": "every",
    "unlabeled_reducible_digraphs_some_loops": "some_loops",
    "unlabeled_reducible_digraphs_every_loops": "every_loops",
    "unlabeled_strong_all_valid": "all_valid",
    "unlabeled_strong_uee": "uee",
}
REVIEWED_ASSIGNMENTS = {
    'unlabeled_reducible_digraphs_every': {
        'oeis_id': 'A401994', 'offset': 1,
        'literal_name': 'Number of digraphs on n unlabeled nodes, self-loops disallowed, that are reducible for every election of source-SCC headers.',
        'source': 'Assignment reviewed 2026-11-11; published NAME/OFFSET rechecked 2026-11-17 (OEIS revision 8).',
    },
    'unlabeled_reducible_digraphs_some_loops': {
        'oeis_id': 'A401995', 'offset': 1,
        'literal_name': 'Number of digraphs on n unlabeled nodes, self-loops allowed, that are reducible for some election of source-SCC headers.',
        'source': 'Assignment reviewed 2026-11-11; published NAME/OFFSET rechecked 2026-11-17 (OEIS revision 6).',
    },
    'unlabeled_reducible_digraphs_some': {
        'oeis_id': 'A399885', 'offset': 1,
        'literal_name': 'Number of digraphs on n unlabeled nodes, self-loops disallowed, that are reducible for some election of source-SCC headers.',
        'source': 'Author assignment and public draft NAME/OFFSET checked 2026-11-04; editing, not yet proposed or published.',
    },
    'unlabeled_reducible_digraphs_every_loops': {
        'oeis_id': 'A402354', 'offset': 1,
        'literal_name': 'Number of digraphs on n unlabeled nodes, self-loops allowed, that are reducible for every election of source-SCC headers.',
        'source': 'Published NAME/OFFSET checked 2026-11-18 (OEIS revision 6); existing exact certificate preserved.',
    },
    'unlabeled_strong_all_valid': {
        'oeis_id': 'A402355', 'offset': 1,
        'literal_name': 'Number of strongly connected digraphs on n unlabeled nodes that are reducible as a flow graph rooted at every node.',
        'source': 'Published NAME/OFFSET checked 2026-11-18 (OEIS revision 6); existing exact certificate preserved.',
    },
    'unlabeled_strong_uee': {
        'oeis_id': 'A402357', 'offset': 1,
        'literal_name': 'Number of strongly connected digraphs on n unlabeled nodes such that for every node h, every strongly connected component of D - h receives exactly one edge from outside.',
        'source': 'Published NAME/OFFSET checked 2026-11-18 (OEIS revision 6); existing exact certificate preserved.',
    },
}
PROGRAMS = {
    "unlabeled_reducible_elections": (
        "UNLABELED_ELECTION_PROGRAM_CERTIFICATE.json",
        "enum_aggregate_unlabeled_election_mathematical_PROGRAM_certificate_v1",
        "independently_verified_FR1240_complete_mathematical_source_domain_PROGRAM",
        "c00b11b2b9631c58761264ca267dd3edc77c137539704779ca9e34d9baf81239", 63),
    "unlabeled_reducible_cfgs": (
        "UNLABELED_CFG_PROGRAM_CERTIFICATE.json",
        "enum_entire_unlabeled_CFG_mathematical_PROGRAM_certificate_v1",
        "independently_verified_FR1241_complete_entire_mathematical_source_domain_PROGRAM",
        "6bcec36816ed69797e1ac1f93ad935adaecc68f3dde2463dfabede9fbf09c796", 26),
}


def definitions(tree: ast.AST) -> dict:
    result = {}

    def visit(node, prefix=""):
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            name = prefix + node.name
            assert name not in result, (name, "Duplicate source definition")
            result[name] = node
            prefix = name + "."
        for child in ast.iter_child_nodes(node):
            visit(child, prefix)

    visit(tree)
    return result


def symbols(value) -> set[str]:
    if isinstance(value, str):
        return {value} if re.fullmatch(r"ReducibleFlow\.Formal\.[A-Za-z0-9_]+", value) else set()
    if isinstance(value, dict):
        return set().union(*(symbols(v) for v in value.values()))
    if isinstance(value, list):
        return set().union(*(symbols(v) for v in value))
    return set()


def resolve_binding(documents: dict, pointer: str) -> dict:
    name, fragment = pointer.split("#", 1)
    assert name in documents and fragment.startswith("/"), "Unpinned binding document"
    value = documents[name]
    for field in fragment[1:].split("/"):
        value = value[int(field)] if isinstance(value, list) else value[field]
    assert isinstance(value, dict)
    return value


def remove_identical_immutable_reassignments(nodes: list) -> list:
    """Only idempotent writes of identical literal tuples/constants may vanish.

    The supplied script repeats 14 immutable constant assignments which core.py
    writes once. Never normalize mutable dictionaries, calls, changed values or
    cache resets; these have independently observable source semantics.
    """
    def immutable(node):
        return isinstance(node, ast.Constant) or (
            isinstance(node, ast.Tuple) and all(immutable(child) for child in node.elts))

    seen = {}
    result = []
    for node in nodes:
        assert isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
        name = node.targets[0].id
        fingerprint = normalized_function_dumps(node)["legacy_ast_with_empty_fields"]
        if immutable(node.value) and seen.get(name) == fingerprint:
            continue
        result.append(node)
        seen[name] = fingerprint
    return result


def verified_unlabeled_programs(formal: Path, marker: dict, report: dict) -> dict:
    evidence = formal / marker["evidence"]
    assert file_digest(evidence / "report.json") == marker["report_sha256"]
    assert report["success"] and report["phase"] == "complete" and report["actual_exit"] == 0
    assert all(report["axiom_audit"][k] == 0 for k in ("unexpected_axioms", "missing", "extra", "duplicates"))
    assert report["toolchain"] == marker["toolchain"] == "leanprover/lean4:v4.35.0-rc3"
    manifest = json.loads((evidence / "source_manifest.json").read_text(encoding="utf-8-sig"))
    receipt = json.loads((evidence / "receipt.json").read_text(encoding="utf-8-sig"))
    assert receipt["status"] == "verified" and receipt["commit"] == receipt["verified_commit"] == marker["commit"]
    assert hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest() == receipt["source_manifest_sha256"]
    audit = evidence / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit)

    def document(name):
        assert Path(name).name == name and name.endswith(".json")
        assert file_digest(formal / name) == manifest["enum_paper/formal/" + name], (name, "Unverified metadata")
        return json.loads((formal / name).read_text())

    root = formal.parents[1] / "rfg_enum"
    result = {}
    for program, (filename, schema, status, expected_sha, count) in PROGRAMS.items():
        certificate = document(filename)
        assert (certificate["schema"], certificate["status"], certificate["program"]) == (schema, status, program)
        assert certificate["whole_program_gate"].startswith("CLOSED_mathematical_source_domain_")
        assert certificate["source"]["sha256"] == expected_sha == file_digest(root / (program + ".py"))
        assert certificate["source"]["source_unchanged"]
        module = certificate["kernel_module"]
        assert Path(module).name == module and module.endswith(".lean")
        assert certificate["kernel_module_sha256"] == report["source_sha256"][Path(module).stem] == file_digest(formal / module)
        tree = ast.parse((root / (program + ".py")).read_text())
        nodes = definitions(tree)
        documents = {}
        for snapshot in certificate.get("binding_manifest_snapshots", []):
            name = snapshot["path"]
            documents[name] = document(name)
            assert file_digest(formal / name) == snapshot["sha256"], "Binding snapshot changed"
        records = certificate.get("definition_bindings", certificate.get("definitions"))
        assert len(records) == len(nodes) == count
        assert {row["qualified_name"] for row in records} == set(nodes)
        refs = set()
        for row in records:
            name = row["qualified_name"]
            verified_function_fingerprint(program, nodes[name], row)
            binding = resolve_binding(documents, row["binding"]) if "binding" in row else row
            assert binding["qualified_name"] == name and binding["ast_sha256"] == row["ast_sha256"]
            assert binding["source_sha256"] == row["source_sha256"]
            bound_refs = symbols(binding)
            assert bound_refs and bound_refs <= audited, (name, "Missing audited source contract", bound_refs - audited)
            refs.update(bound_refs)
        assert len(certificate["requirement_review"]) == 7
        requirements = symbols(certificate["requirement_review"])
        assert requirements and requirements <= audited, "Unaudited whole-program requirements"
        refs.update(requirements)

        globals_doc = documents[certificate["globals_imports_binding"]] if "globals_imports_binding" in certificate else certificate
        if program == "unlabeled_reducible_elections":
            assert len(globals_doc["global_assignments"]) == 30
            assert len(globals_doc["import_blocks"]) == 2 and len(globals_doc["imported_aliases"]) == 11
            global_rows = globals_doc["global_assignments"] + globals_doc["import_blocks"]
        else:
            global_rows = [certificate["global_dictionary"]]
            assert certificate["global_dictionary"]["initial_namespaces"] == ["B", "D", "A", "dm", "Am", "W", "cont"]
        assert len(globals_doc["standard_imports"]) == 6
        for row in global_rows + globals_doc["standard_imports"]:
            matches = [node for node in ast.walk(tree) if getattr(node, "lineno", None) == row["start_line"]
                       and getattr(node, "end_lineno", None) == row["end_line"]]
            assert any(row["ast_sha256"] in {hashlib.sha256(dump.encode()).hexdigest()
                       for dump in normalized_function_dumps(node).values()} for node in matches), "Global/import AST differs"
        global_refs = symbols(globals_doc)
        assert global_refs <= audited, "Unaudited global/import contract"
        refs.update(global_refs)
        result[program] = {
            "status": "independently_verified_closed", "whole_mathematical_program_verified": True,
            "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
            "certificate": filename, "certificate_sha256": file_digest(formal / filename),
            "program_source_sha256": expected_sha, "definitions_reviewed": count,
            "audited_contract_declarations": len(refs), "source_module": module,
            "source_module_sha256": report["source_sha256"][Path(module).stem],
            "cpython_interpreter_certificate": False,
        }
    return result


def verified_unlabeled_family_certificates(formal: Path, marker: dict, report: dict,
                                           proposals: list, programs: dict) -> dict:
    port = programs["unlabeled_reducible_elections"]
    assert port["whole_mathematical_program_verified"] and port["verified_checkpoint"] == marker["commit"]
    root = formal.parents[1] / "rfg_enum"
    source_tree = ast.parse((root / "unlabeled_reducible_elections.py").read_text())
    source_nodes = definitions(source_tree)
    core_tree = ast.parse((root / "core.py").read_text(encoding="utf-8"))
    # core.py includes historical repeated definitions outside this family;
    # its catalogue uses the final module-level definitions of the same names.
    core_nodes = {}
    for node in core_tree.body:
        core_nodes.update(definitions(node))
    assert set(source_nodes) - set(core_nodes) == {"unlabeled_election_sequence"}
    for name in set(source_nodes) & set(core_nodes):
        assert set(normalized_function_dumps(source_nodes[name]).values()) & set(normalized_function_dumps(core_nodes[name]).values()), (name, "Catalogue helper differs from certified source")
    globals_doc = json.loads((formal / "ELECTION_MODULE_GLOBAL_SOURCE_BINDINGS.json").read_text())
    target_names = {target for row in globals_doc["global_assignments"] for target in row["targets"]}
    def assignments(tree):
        return [node for node in tree.body if isinstance(node, ast.Assign)
                and any(isinstance(target, ast.Name) and target.id in target_names for target in node.targets)]
    source_assignments = assignments(source_tree)
    assert len(source_assignments) == len(globals_doc["global_assignments"]) == 30
    for node, row in zip(source_assignments, globals_doc["global_assignments"]):
        assert row["ast_sha256"] in {hashlib.sha256(value.encode()).hexdigest()
                                     for value in normalized_function_dumps(node).values()}
    source_globals = remove_identical_immutable_reassignments(source_assignments)
    core_globals = remove_identical_immutable_reassignments(assignments(core_tree))
    assert len(source_globals) == len(core_globals) == 16
    for supplied, current in zip(source_globals, core_globals):
        assert set(normalized_function_dumps(supplied).values()) & set(normalized_function_dumps(current).values()), "Catalogue cold globals differ"
    for row in globals_doc["imported_aliases"]:
        verified_function_fingerprint("catalogue imported helper", core_nodes[row["alias"]], row)
    catalogue = {}
    for node in ast.walk(core_tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "dict":
            fields = {keyword.arg: keyword.value for keyword in node.keywords}
            key = fields.get("key")
            if isinstance(key, ast.Constant) and key.value in FAMILIES:
                assert key.value not in catalogue
                catalogue[key.value] = fields
    assert set(catalogue) == set(FAMILIES)
    result = {}
    for key, mode in FAMILIES.items():
        proposal, = [p for p in proposals if p["key"] == key]
        assignment = REVIEWED_ASSIGNMENTS.get(key)
        if proposal.get('oeis_id') is not None:
            assert assignment is not None, 'New A-number requires an explicit assignment review'
            assert (proposal['oeis_id'], proposal['name'], proposal['offset']) == (
                assignment['oeis_id'], assignment['literal_name'], assignment['offset']), 'Unreviewed unlabeled assignment'
        assert proposal["offset"] == 1 and proposal["prog_file"] == "unlabeled_reducible_elections.py"
        if mode in {"some", "every", "some_loops", "every_loops"}:
            expected_name = ("Number of digraphs on n unlabeled nodes, self-loops "
                             + ("allowed" if mode.endswith("_loops") else "disallowed")
                             + ", that are reducible for " + mode.split("_")[0]
                             + " election of source-SCC headers.")
        elif mode == "all_valid":
            expected_name = "Number of strongly connected digraphs on n unlabeled nodes that are reducible as a flow graph rooted at every node."
        else:
            expected_name = "Number of strongly connected digraphs on n unlabeled nodes such that for every node h, every strongly connected component of D - h receives exactly one edge from outside."
        assert proposal["name"] == expected_name, "Unreviewed family NAME"
        query = 'lambda n: count_nonisomorphic_by_burnside(n, ' + repr(mode) + ')'
        expected = ast.parse(query, mode="eval").body
        assert set(normalized_function_dumps(catalogue[key]["fn"]).values()) & set(normalized_function_dumps(expected).values()), (key, "Catalogue mode/flags changed")
        result[key] = {
            "status": "independently_verified_closed", "entry_certificate_schema": "unlabeled_election_family_v1",
            "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
            "catalogue_key": key, "oeis_id": proposal.get('oeis_id'), "literal_name": proposal["name"], "offset": 1,
            "assignment_review": assignment if proposal.get('oeis_id') else None,
            "reference_query": query, "native_query": "electionUnlabeledPublicBurnsideQuery",
            "native_sequence": "electionUnlabeledPublicSequenceQuery", "mode": mode,
            "source_program_certificate": port["certificate"], "source_program_certificate_sha256": port["certificate_sha256"],
            "program_source_sha256": port["program_source_sha256"], "catalogue_helpers_ast_equal": 62,
            "catalogue_cold_globals_equal": 16, "identical_immutable_literal_reassignments_removed": 14,
            "cpython_interpreter_certificate": False,
            "standalone_recurrence_equivalence_review": (
                "Entire supplied unlabeled-election mathematical PROGRAM and all six positive sequence exports verified. "
                "All 62 catalogue-side function/class/helper bodies match the certified source; exact mode, loop flags "
                "and positive offset are checked. Source-produced graph counts and cache histories, not a CPython interpreter certificate."),
        }
    return result
