"""Review exact valid-header interfaces against independently checked evidence.

Selector slices alone do not certify the whole PROGRAM. Its separate complete
source-domain certificate is checked before accepting the final self-core port.
"""
from __future__ import annotations

from rfg_enum.formal_evidence import audited_declarations

import ast
import json
from pathlib import Path
import re

from rfg_enum.oeis_entry_proofs import (
    catalogue_query_nodes, file_digest, normalized_function_dumps,
    verified_function_fingerprint, verify_catalogue_query,
)
from rfg_enum.oeis_valid_header_program_proofs import verified_valid_header_program


REVIEWED_ASSIGNMENTS = {
    "labeled_strong_two_valid_headers": {
        "oeis_id": "A401993", "offset": 2,
        "literal_name": "Number of strongly connected digraphs on n labeled nodes that are reducible as a flow graph rooted at node 1 and also rooted at node 2.",
        "source": "Assignment reviewed 2026-11-11; published NAME/OFFSET rechecked 2026-11-17 (OEIS revision 6).",
    },
    "labeled_reducible_selfcores": {
        "oeis_id": "A399853", "offset": 2,
        "literal_name": "Number of strongly connected digraphs on n labeled nodes, reducible as a flow graph rooted at node 1 and also rooted at node 2, in which every proper region block of the decomposition rooted at node 1 avoiding node 2 is a single node.",
        "source": "Author assignment and public draft NAME/OFFSET checked 2026-11-04; proposed, not published. Michel Marcus included a(15) in DATA.",
    },
    "labeled_strong_no_valid_header": {
        "oeis_id": "A398815", "offset": 1,
        "literal_name": "Number of strongly connected digraphs on n labeled nodes that are reducible as a flow graph rooted at no node.",
        "source": "Author ledger and public draft reviewed 2026-10-28; proposed, not published.",
    },
    "labeled_reducible_digraphs_some": {
        "oeis_id": "A399554", "offset": 1,
        "literal_name": "Number of digraphs on n labeled nodes that are reducible for some election of source-SCC headers: some choice of one node per source SCC makes the virtual-rooted flow graph reducible.",
        "source": "Author ledger and public draft reviewed 2026-10-28; proposed, not published.",
    },
    "labeled_reducible_digraphs_every": {
        "oeis_id": "A401522", "offset": 1,
        "literal_name": "Number of digraphs on n labeled nodes that are reducible for every election of source-SCC headers: each choice of one node per source SCC makes the virtual-rooted flow graph reducible.",
        "source": "Author ledger and public draft reviewed 2026-10-28; proposed, not published.",
    },
    "labeled_strong_some_valid_header": {
        "oeis_id": "A401321", "offset": 1,
        "literal_name": "Number of strongly connected digraphs on n labeled nodes that are reducible as a flow graph rooted at some node.",
        "source": "Author confirmed the main-family assignment and exact NAME on 2026-10-20; draft, not publication.",
    },
}


REVIEWED_FAMILIES = {
    "labeled_strong_some_valid_header": (1, "some", "OeisStrongSomeHeaderFamily",
        "OeisStrongSomeHeaderNumber", "OeisStrongSomeHeaderNative", "oeis_strong_some",
        "lambda n: count_labeled_strong_valid_headers(n, 'some')"),
    "labeled_strong_two_valid_headers": (2, "two", "OeisStrongSelectedHeadersFamily",
        "OeisStrongTwoHeadersNumber", "OeisStrongTwoHeadersNative", "oeis_strong_two",
        "lambda n: count_labeled_strong_s_valid(n, 2)"),
    "labeled_strong_no_valid_header": (1, "no", "OeisStrongNoHeaderFamily",
        "OeisStrongNoHeaderNumber", "OeisStrongNoHeaderNative", "oeis_strong_no",
        "lambda n: _strong_labeled(n) - count_labeled_strong_valid_headers(n, 'some')"),
    "labeled_reducible_digraphs_some": (1, "some", "OeisLabeledElectionFamily",
        "OeisLabeledElectionNumber", "OeisLabeledElectionNative", "oeis_labeled_election",
        "lambda n: count_labeled_election_exact(n, 'some')"),
    "labeled_reducible_digraphs_every": (1, "every", "OeisLabeledElectionFamily",
        "OeisLabeledElectionNumber", "OeisLabeledElectionNative", "oeis_labeled_election",
        "lambda n: count_labeled_election_exact(n, 'every')"),
}


def verified_valid_header_family_certificates(formal: Path, marker: dict,
                                             report: dict, proposals: list) -> dict:
    program_certificate = verified_valid_header_program(formal, marker, report)
    registry_path = formal / "OEIS_EXTENSION_LEDGER.json"
    manifest = json.loads((formal / marker["evidence"] / "source_manifest.json").read_text(encoding="utf-8-sig"))
    assert file_digest(registry_path) == manifest["enum_paper/formal/OEIS_EXTENSION_LEDGER.json"]
    registry = json.loads(registry_path.read_text(encoding="utf-8"))
    records = registry.get("exact_unassigned_family_certificates", {})
    audit_path = formal / marker["evidence"] / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit_path) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit_path)
    core_path = formal.parents[1] / "rfg_enum/core.py"
    program_path = core_path.parent / "valid_header_elections.py"
    expected_program_sha = "e9a222178dc5be849b7df0e4d77ee4a5d2488d83a4446c659491d6366ffda7ce"
    assert file_digest(program_path) == expected_program_sha, "Reviewed valid-header source changed"
    core_defs = {n.name: n for n in ast.parse(core_path.read_text(encoding="utf-8")).body if isinstance(n, ast.FunctionDef)}
    public_defs = {n.name: n for n in ast.parse(program_path.read_text(encoding="utf-8")).body if isinstance(n, ast.FunctionDef)}
    result = {}
    for key, (offset, mode, family, number, native, prefix, query) in REVIEWED_FAMILIES.items():
        certificate = records.get(key)
        if certificate is None or certificate.get("independent_acceptance_pending", True):
            continue
        matches = [p for p in proposals if p["key"] == key]
        assert len(matches) == 1
        proposal = matches[0]
        assert certificate["assigned_id"] is None, "Historical family certificate changed"
        assignment = REVIEWED_ASSIGNMENTS.get(key)
        if proposal.get("oeis_id") is not None:
            assert assignment is not None, "New assignment requires review"
            assert (proposal["oeis_id"], proposal["name"], proposal["offset"]) == (
                assignment["oeis_id"], assignment["literal_name"], assignment["offset"]), "Unreviewed exact entry assignment"
        assert certificate["family_key"] == key
        assert certificate["literal_NAME"] == proposal["name"]
        assert certificate["offset"] == proposal["offset"] == offset
        assert proposal["prog_file"] == "valid_header_elections.py"
        assert proposal["program_family"] == "valid_header_elections"
        assert certificate["public_reference_sha256"] == expected_program_sha
        assert certificate["literal_number"] == number and certificate["native_query"] == native
        assert certificate["literal_graph_family"] == (family if mode != "two" else
            "OeisStrongSelectedHeadersFamily(Fin n,initialRootSubset n 2)")
        assert all(certificate[f] is True for f in (
            "literal_graph_count_and_all_order_evaluator_proved", "exact_public_selector_slice_proved", "no_finite_prefix_substitute"))
        assert certificate.get("no_CPython_interpreter_or_other_mode_claim",
            certificate.get("no_CPython_interpreter_or_argument_cache_ABI_claim")) is True
        verify_catalogue_query(core_path, {**proposal, "oeis_id": None}, {"reference_query": query})
        node = catalogue_query_nodes(core_path, key)[0]
        actual_query_dumps = set(normalized_function_dumps(node).values())
        assert certificate["literal_source_record"]["core_callback_AST"] in actual_query_dumps
        public_query = certificate["literal_source_record"]["actual_public_callback_AST"]
        if mode == "two":
            assert not certificate["core_source_callback_AST_identical"]
            assert certificate["core_dispatch_adapter"] == "oeis_strong_two_core_public_callback_equivalence"
            public_node = ast.parse("lambda n: count_labeled_strong_two_valid(n)", mode="eval").body
            assert public_query in normalized_function_dumps(public_node).values()
        else:
            assert certificate["core_source_callback_AST_identical"] and public_query in actual_query_dumps
        refs = list(certificate["all_order_positive_theorems"])
        assert refs and len(refs) == len(set(refs))
        typed_shared = []
        for field in ("accepted_shared_cache_positive_refs", "accepted_shared_helper_source_refs",
                      "accepted_preparation_and_numerical_positive_refs"):
            extra = certificate.get(field, [])
            assert isinstance(extra, list)
            names = []
            for ref in extra:
                if isinstance(ref, dict):
                    assert ref["kind"] in {"def", "abbrev", "theorem"} or ref == {
                        "module": "StandaloneValidHeaderElectionArrays", "kind": "structure",
                        "name": "ReducibleFlow.Formal.StandaloneValidHeaderElectionPrepared"}
                    assert ref["name"].startswith("ReducibleFlow.Formal.") and ref["name"] in audited
                    typed_shared.append(ref)
                    name = ref["name"].removeprefix("ReducibleFlow.Formal.")
                    if ref["kind"] == "theorem" and name not in refs:
                        refs.append(name)
                else:
                    assert isinstance(ref, str)
                    name = ref
                    if name not in refs:
                        refs.append(name)
                names.append(name)
            assert len(names) == len(set(names))
        selector = prefix + ("_" + mode if prefix == "oeis_labeled_election" else "") + "_literal_selector"
        required = {prefix + suffix for suffix in (
            "_native_export", "_complete_native_table", "_native_table_default", "_integer_inclusive_range")}
        required.add(selector)
        if prefix == "oeis_labeled_election":
            required |= {"oeis_labeled_election_extract_compile", "oeis_labeled_election_compile_extract",
                         "oeis_labeled_election_literal_count", "oeis_labeled_election_virtual_header_iff"}
            assert certificate["mode_argument"] == mode
            assert certificate["qualifying_graphs_not_graph_election_pairs_counted"]
            assert certificate["self_loops_allowed"] is False
        else:
            inverse_prefix = "oeis_strong_selected" if mode == "two" else prefix
            required |= {inverse_prefix + "_extract_compile", inverse_prefix + "_compile_extract", prefix + "_literal_count"}
            if mode == "two":
                required |= {"oeis_strong_two_fixed_physical_nodes", "oeis_strong_two_core_vall_literal",
                    "oeis_strong_two_core_public_callback_equivalence", "oeis_strong_two_core_native_export"}
            if mode == "no":
                required |= {"oeis_strong_no_original_distribution", "oeis_strong_no_full_cardinality_partition",
                    "oeis_strong_no_core_native_export", "oeis_strong_no_raw_empty_boundary"}
        assert required <= set(refs), (key, "Missing exact count/selector/adapter clause")
        assert certificate["positive_native_export"] == prefix + "_native_export"
        assert certificate["literal_selector"] == selector
        assert all("ReducibleFlow.Formal." + ref in audited for ref in refs), (key, "Unaudited family theorem")
        sources = dict(certificate["source_sha256_by_module"])
        assert set(sources) == set(certificate["modules"])
        for module, digest in certificate["shared_source_sha256_by_module"].items():
            assert module not in sources or sources[module] == digest
            sources[module] = digest
        assert sources
        assert all(ref["module"] in sources for ref in typed_shared), "Unbound shared module"
        for module, digest in sources.items():
            assert digest == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
        for definition in (family, number, native, certificate["native_table"]):
            assert "ReducibleFlow.Formal." + definition in audited, (key, "Unaudited definition")
        public_fingerprints = {name: verified_function_fingerprint(key, public_defs[name], reference)
            for name, reference in certificate["public_function_ASTs"].items()}
        core_fingerprints = {name: verified_function_fingerprint(key, core_defs[name], reference)
            for name, reference in certificate.get("actual_core_callback_functions", {}).items()}
        # NO's actual core callback is the same arithmetic expression, using
        # exactly these existing public function bodies; TWO has a proved adapter.
        if mode == "no":
            for name in ("_strong_labeled", "count_labeled_strong_valid_headers"):
                core_fingerprints[name] = verified_function_fingerprint(key, core_defs[name],
                    certificate["public_function_ASTs"][name])
        assert core_fingerprints
        assert "valid_header_sequence" in public_fingerprints
        result[key] = {
            "status": "independently_verified_closed", "entry_certificate_schema": "valid_header_family_v1",
            "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
            "registry_sha256": file_digest(registry_path), "catalogue_key": key, "oeis_id": proposal.get("oeis_id"),
            "assignment_review": assignment if proposal.get("oeis_id") else None,
            "historical_unassigned_certificate_preserved": certificate["assigned_id"] is None,
            "literal_name": proposal["name"], "offset": offset, "mode_argument": mode,
            "literal_family": family, "literal_number": number, "native_query": native,
            "native_table": certificate["native_table"], "public_selector_theorem": selector,
            "reference_query": query, "reference_functions": core_fingerprints,
            "public_reference_functions": public_fingerprints, "positive_theorems": refs,
            "audited_shared_declarations": typed_shared,
            "source_sha256_by_module": sources, "standalone_program_source_sha256": expected_program_sha,
            "standalone_reviewed_functions_match": mode != "two", "cpython_interpreter_certificate": False,
            "whole_valid_header_program_verified": False, "selfcore_certificate_claimed": False,
            "standalone_recurrence_equivalence_review": (
                "Exact literal family/count/native/core callback and positive-offset public selector slice "
                "independently verified. This does not close self-cores, other modes, the whole six-output "
                "valid-header PROGRAM or the CPython interpreter."),
            "scope": "Reviewed literal family, with an A-number only when its exact NAME/offset assignment is separately reviewed above. Source-SCC elections count qualifying graphs once, not graph/election pairs. Fixed TWO means physical nodes 1 and 2; public positive offsets retained.",
        }
    if program_certificate is not None:
        result["labeled_reducible_selfcores"] = _verified_selfcore_family(
            formal, marker, report, proposals, records["labeled_reducible_selfcores"],
            core_path, core_defs, public_defs, audited, program_certificate)
        for certificate in result.values():
            certificate["whole_valid_header_program_verified"] = True
            certificate["standalone_valid_header_program_certificate"] = program_certificate
            certificate["standalone_recurrence_equivalence_review"] = (
                "Exact literal family/count/native/core callback and public selector independently verified. "
                "The separately source-bound whole mathematical PROGRAM certificate covers all six APIs, "
                "50 top-level and 10 nested functions. No CPython interpreter or ABI certificate.")
    return result


def _verified_selfcore_family(formal, marker, report, proposals, certificate,
                             core_path, core_defs, public_defs, audited, program_certificate):
    """Finish local review of the previously pending, now kernel-backed export.

    The remote candidate's historical pending flag is not rewritten. Acceptance
    here requires the whole source port AND every exact family/selector clause.
    """
    key = "labeled_reducible_selfcores"
    matches = [proposal for proposal in proposals if proposal["key"] == key]
    assert len(matches) == 1
    proposal = matches[0]
    assert certificate["assigned_id"] is None, "Historical family certificate changed"
    assignment = REVIEWED_ASSIGNMENTS.get(key)
    if proposal.get("oeis_id") is not None:
        assert assignment is not None
        assert (proposal["oeis_id"], proposal["name"], proposal["offset"]) == (
            assignment["oeis_id"], assignment["literal_name"], assignment["offset"]), "Unreviewed self-core assignment"
    legacy_name = ("Number of strongly connected digraphs on n labeled nodes, reducible as a flow graph rooted at node 1 "
        "and also rooted at node 2, in which every single-entry strongly connected region of the decomposition at node 1 "
        "avoiding node 2 is a single node.")
    reviewed_name = ("Number of strongly connected digraphs on n labeled nodes, reducible as a flow graph rooted at node 1 "
        "and also rooted at node 2, in which every proper region block of the decomposition rooted at node 1 avoiding "
        "node 2 is a single node.")
    assert certificate["family_key"] == key and certificate["literal_NAME"] == legacy_name
    assert proposal["name"] == reviewed_name, "Unreviewed self-core NAME change"
    assert certificate["offset"] == proposal["offset"] == 2
    assert proposal["prog_file"] == "valid_header_elections.py" and proposal["program_family"] == "valid_header_elections"
    assert certificate["public_reference_sha256"] == program_certificate["standalone_source_sha256"]
    expected = {"literal_graph_family": "OeisLabeledSelfcoreFamily", "literal_number": "OeisLabeledSelfcoreNumber",
        "native_query": "OeisLabeledSelfcoreNative", "native_table": "OeisLabeledSelfcoreNativeTable",
        "literal_full_count": "selfcore_original_WHOLE_literal_family_ALL_physical_labels_count",
        "positive_native_export": "selfcore_source_actual_ALL_orders_native_literal_graph_export",
        "complete_native_table": "selfcore_source_actual_ENTIRE_native_table",
        "table_length": "selfcore_source_actual_ENTIRE_native_table_length",
        "table_getter": "selfcore_source_actual_ENTIRE_native_table_getter",
        "default_getter": "selfcore_source_actual_ENTIRE_native_table_default",
        "literal_selector": "selfcore_source_actual_literal_selector",
        "integer_inclusive_offset_range": "selfcore_source_actual_integer_ENTIRE_inclusive_range"}
    for field, value in expected.items():
        assert certificate[field] == value, (key, field)
    for field in ("literal_graph_count_and_all_order_evaluator_proved", "exact_public_selector_slice_proved",
                  "full_physical_labels_and_two_fixed_roots_preserved", "qualifying_graphs_not_graph_root_pairs_counted",
                  "core_source_callback_AST_identical", "no_finite_prefix_substitute"):
        assert certificate[field] is True
    assert certificate["self_loops_allowed"] is False
    refs = list(certificate["all_order_positive_theorems"])
    required = set(expected.values()) - {expected[field] for field in (
        "literal_graph_family", "literal_number", "native_query", "native_table")}
    required |= {"selfcore_original_WHOLE_shape_iff_literal_regions", "selfcore_original_WHOLE_literal_family_count",
        "selfcore_source_actual_initial_state_models", "selfcore_source_actual_CANONICAL_ALL_orders_execution_count_models",
        "selfcore_source_actual_signed_count_invalid", "selfcore_source_actual_signed_count_valid",
        "selfcore_source_actual_selector_BELOW_offset", "selfcore_source_actual_unknown_selector",
        "selfcore_source_actual_ENTIRE_literal_selector_count_models", "selfcore_source_actual_ALL_orders_native_export"}
    assert required <= set(refs) and len(refs) == len(set(refs))
    for ref in certificate["accepted_preparation_and_numerical_positive_refs"]:
        assert ref["kind"] == "theorem" and ref["module"] in certificate["modules"]
        assert ref["name"] in audited
        refs.append(ref["name"].removeprefix("ReducibleFlow.Formal."))
    assert all("ReducibleFlow.Formal." + ref in audited for ref in refs)
    for field in ("literal_graph_family", "literal_number", "native_query", "native_table"):
        assert "ReducibleFlow.Formal." + expected[field] in audited
    sources = certificate["source_sha256_by_module"]
    assert set(sources) == set(certificate["modules"])
    for module, digest in sources.items():
        assert digest == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
    query = "lambda n: count_labeled_selfcores(n)"
    verify_catalogue_query(core_path, {**proposal, "oeis_id": None}, {"reference_query": query})
    callback = catalogue_query_nodes(core_path, key)[0]
    actual = set(normalized_function_dumps(callback).values())
    assert certificate["literal_source_record"]["core_callback_AST"] in actual
    assert certificate["literal_source_record"]["actual_public_callback_AST"] in actual
    assert certificate["literal_source_record"]["literal_name"] == legacy_name
    public_fingerprints = {name: verified_function_fingerprint(key, public_defs[name], reference)
                           for name, reference in certificate["public_function_ASTs"].items()}
    assert {"count_labeled_selfcores", "valid_header_sequence", "_sc_mid", "_sc_table", "_compositions_pos"} <= public_fingerprints.keys()
    core_fingerprints = {"count_labeled_selfcores": verified_function_fingerprint(
        key, core_defs["count_labeled_selfcores"], certificate["public_function_ASTs"]["count_labeled_selfcores"])}
    return {
        "status": "independently_verified_closed", "entry_certificate_schema": "valid_header_selfcore_family_v1",
        "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
        "registry_sha256": file_digest(formal / "OEIS_EXTENSION_LEDGER.json"),
        "catalogue_key": key, "oeis_id": proposal.get("oeis_id"), "literal_name": proposal["name"], "offset": 2,
        "assignment_review": assignment if proposal.get("oeis_id") else None,
        "historical_candidate_literal_name": legacy_name,
        "catalogue_NAME_review": "The current proper-region-block wording names the exact recursive HierarchyDescent family in OeisLabeledSelfcoreFamily; the shape-iff-literal-regions and both inverse/count theorems are required above. No arbitrary single-entry induced-subgraph interpretation. Existing catalogue wording is preserved; no count or PROGRAM source change.",
        "literal_family": expected["literal_graph_family"], "literal_number": expected["literal_number"],
        "native_query": expected["native_query"], "native_table": expected["native_table"],
        "public_selector_theorem": expected["literal_selector"], "positive_theorems": refs,
        "reference_query": query, "reference_functions": core_fingerprints,
        "public_reference_functions": public_fingerprints, "source_sha256_by_module": sources,
        "standalone_program_source_sha256": program_certificate["standalone_source_sha256"],
        "standalone_reviewed_functions_match": True, "cpython_interpreter_certificate": False,
        "selfcore_certificate_claimed": True, "remote_candidate_pending_flag_preserved": certificate["independent_acceptance_pending"],
        "scope": "Literal loopless labeled self-core family with physical roots 1 and 2 fixed; full all-order count/export, offset-2 selector and mathematical source-domain PROGRAM. No graph/root-pair overcount or interpreter claim.",
    }
