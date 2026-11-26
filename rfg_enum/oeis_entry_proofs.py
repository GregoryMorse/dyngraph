"""Bind assigned-entry certificates to an independently verified checkpoint.

Source/count/native-evaluator certification is distinct from CPython execution.
This module never compiles Lean, evaluates sequences, or alters proof ledgers.
"""
from __future__ import annotations

from rfg_enum.formal_evidence import audited_declarations

import ast
import copy
import hashlib
import inspect
import json
from pathlib import Path
import re
from functools import lru_cache


def file_digest(path: Path) -> str:
    # Historical certificate hashes are resolved only after verifying the
    # complete current port, its kernel reports and exact migration lineage.
    from rfg_enum.formal_evidence import certificate_input_digest
    return certificate_input_digest(path)


def reference_function_node(query: str, definitions: dict) -> ast.FunctionDef:
    body = ast.parse(query, mode="eval").body
    assert isinstance(body, ast.Lambda), "Expected an explicit catalogue query"
    call = body.body.value if isinstance(body.body, ast.Subscript) else body.body
    assert isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
    return definitions[call.func.id]


def normalized_function_dumps(node: ast.FunctionDef) -> dict[str, str]:
    # Python 3.13+ omits empty lists in ast.dump by default. Older Python
    # includes them, which is the certificate's fingerprint protocol.
    options = {"include_attributes": False}
    if "show_empty" in inspect.signature(ast.dump).parameters:
        options["show_empty"] = True
    # Python 3.12+ adds an empty type_params field absent from the server's
    # older AST. It carries no semantics here; no nonempty field is dropped.
    legacy = copy.deepcopy(node)
    for child in ast.walk(legacy):
        if "type_params" in child._fields:
            assert not child.type_params, "Generic AST needs explicit review"
            child._fields = tuple(field for field in child._fields if field != "type_params")
    return {"native_ast_with_empty_fields": ast.dump(node, **options),
            "legacy_ast_with_empty_fields": ast.dump(legacy, **options)}


def verified_function_fingerprint(aid: str, node: ast.FunctionDef, reference: dict) -> dict:
    matched = [mode for mode, dump in normalized_function_dumps(node).items()
               if hashlib.sha256(dump.encode()).hexdigest() == reference["ast_sha256"]
               and ("dump_bytes" not in reference or len(dump.encode()) == reference["dump_bytes"])]
    assert matched, (aid, node.name, "Current Python source differs from reviewed native port")
    return {"function_ast_sha256": reference["ast_sha256"], "function_ast_protocol": matched[0]}


@lru_cache(maxsize=1)
def _catalogue_query_index(source: str) -> dict[str, list[tuple[ast.AST, ast.AST]]]:
    """Index exact source text once; altered input always has a different key."""
    matches = {}
    for candidate in ast.walk(ast.parse(source)):
        if isinstance(candidate, ast.Dict):
            fields = {field.value: value for field, value in zip(candidate.keys, candidate.values)
                      if isinstance(field, ast.Constant) and isinstance(field.value, str)}
        elif isinstance(candidate, ast.Call) and isinstance(candidate.func, ast.Name) and candidate.func.id == "dict":
            fields = {keyword.arg: keyword.value for keyword in candidate.keywords}
        else:
            continue
        if (isinstance(fields.get("key"), ast.Constant) and isinstance(fields["key"].value, str)
                and isinstance(fields.get("fn"), ast.Lambda)):
            matches.setdefault(fields["key"].value, []).append((candidate, fields["fn"]))
    return matches


def catalogue_query_nodes(core_path: Path, key: str, *, whole_record: bool = False) -> list[ast.AST]:
    """Read the actual lambda/record, without reparsing the entire core per row."""
    source = core_path.read_text(encoding="utf-8")
    # Fresh copies prevent callers from corrupting the exact-text cache.
    return [copy.deepcopy(row[0 if whole_record else 1])
            for row in _catalogue_query_index(source).get(key, [])]


def verify_catalogue_query(core_path: Path, proposal: dict, certificate: dict) -> None:
    matches = catalogue_query_nodes(core_path, proposal["key"])
    assert len(matches) == 1
    current = normalized_function_dumps(matches[0])
    query = ast.parse(certificate["reference_query"], mode="eval").body
    assert set(current.values()) & set(normalized_function_dumps(query).values()), (
        proposal["oeis_id"], "Current catalogue query/flags changed")
    record = certificate.get("reference_catalogue")
    if record:
        assert (record["key"], record["offset"], record["query"]) == (
            proposal["key"], proposal["offset"], certificate["reference_query"])
        # Orbit certificates fingerprint the entire catalogue dictionary,
        # not merely its fn lambda. Check both semantics and that full record.
        records = catalogue_query_nodes(core_path, proposal["key"], whole_record=True)
        assert len(records) == 1
        assert record["ast_sha256"] in {
            hashlib.sha256(dump.encode()).hexdigest()
            for dump in normalized_function_dumps(records[0]).values()}, (proposal["oeis_id"], "Catalogue record changed")


def verified_standalone_cfg_primary(formal: Path, marker: dict, report: dict,
                                   registry: dict, audited: set[str]) -> dict | None:
    """Bind the primary projection only; do not promote the six-output script."""
    programs = [row for row in registry.get("standalone_program_obligations", [])
                if row["program"] == "rfg_enum/labeled_reducible_cfgs.py"]
    assert len(programs) <= 1, "Duplicate standalone program review"
    if not programs or "primary_execution_progress" not in programs[0]:
        return None
    program = programs[0]
    path = formal.parents[1] / program["program"]
    assert file_digest(path) == program["reference_sha256"], "Standalone PROGRAM changed"
    definitions = {node.name: node for node in ast.parse(path.read_text(encoding="utf-8")).body
                   if isinstance(node, ast.FunctionDef)}
    assert set(program["reference_functions"]) == {
        "reducible_labeled_system", "sequence_terms", "count_labeled_reducible_strong"}
    fingerprints = {name: verified_function_fingerprint("standalone CFG", definitions[name], ref)
                    for name, ref in program["reference_functions"].items()}
    progress = [program["primary_transition_progress"], program["primary_execution_progress"]]
    refs, sources = [], {}
    for stage in progress:
        assert stage["actual_schedule"] == "standaloneCfgCoreCells ++ standaloneCfgOutputCells"
        for field in ("native_primary_evaluator", "native_state"):
            assert "ReducibleFlow.Formal." + stage[field] in audited, (field, "Unaudited")
        stage_refs = stage["all_order_positive_theorems"]
        assert stage_refs and len(stage_refs) == len(set(stage_refs))
        assert stage["source_sha256_by_module"], "Empty standalone source map"
        refs += stage_refs
        for module, digest in stage["source_sha256_by_module"].items():
            assert module not in sources, (module, "Duplicate standalone source")
            assert digest == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
            sources[module] = digest
    required = {"standalone_cfg_cells_within", "standalone_cfg_cells_expression_model",
                "standalone_cfg_initial_unwritten", "standalone_cfg_actual_schedule_ordered",
                "standalone_cfg_actual_dependencies", "standalone_cfg_program_state_exact",
                "standalone_cfg_complete_primary", "standalone_cfg_stored_content_persists",
                "standalone_cfg_strong_count_export", "standalone_cfg_strong_count_core_export"}
    required |= {"standalone_cfg_%s_%s" % (output, clause)
                 for output in ("r", "s", "w") for clause in ("complete", "length", "getter", "name")}
    assert required <= set(refs), "Missing standalone execution/export clause"
    assert len(refs) == len(set(refs)), "Duplicate standalone theorem map"
    assert all("ReducibleFlow.Formal." + theorem in audited for theorem in refs), "Unaudited standalone theorem"
    execution = progress[1]
    assert execution["whole_six_output_program_gate_closed"] is False
    assert execution["cpython_interpreter_certification_claimed"] is False
    assert execution["remaining_outputs"] == ["T", "R2", "S2"]
    ids = ["A398465", "A394955", "A397470"]
    assert program["current_verified_count_native_entries"] == ids
    return {"status": "independently_verified_primary_projection", "program": program["program"],
            "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
            "program_source_sha256": program["reference_sha256"], "reference_functions": fingerprints,
            "verified_entry_ids": ids, "positive_theorems": refs, "source_sha256_by_module": sources,
            "whole_six_output_program_verified": False, "remaining_outputs": ["T", "R2", "S2"],
            "cpython_interpreter_certificate": False,
            "scope": "All-order mathematical port of the actual R/S/W schedule and exact names/getters/zero wrapper. Not the whole six-output program or CPython execution."}


def verified_standalone_everywhere(formal: Path, marker: dict, report: dict,
                                  registry: dict, audited: set[str]) -> dict | None:
    """Promote the full mathematical port only from the exact independent audit.

    The registry is written before its synchronous checkpoint, so its pending
    wording is not itself a proof gate. Source hashes and audited positive
    exports below bind that completed checkpoint to the reviewed program.
    """
    programs = [row for row in registry.get("standalone_program_obligations", [])
                if row["program"] == "rfg_enum/everywhere_reducible.py"]
    assert len(programs) <= 1, "Duplicate everywhere program review"
    final_stage = "dag_count_flatstrong_selector_progress"
    if not programs or final_stage not in programs[0]:
        return None
    program = programs[0]
    path = formal.parents[1] / program["program"]
    assert file_digest(path) == program["reference_sha256"], "Everywhere PROGRAM changed"
    definitions = {node.name: node for node in ast.parse(path.read_text(encoding="utf-8")).body
                   if isinstance(node, ast.FunctionDef)}
    expected_functions = {"_wtop_table", "_flat_assembly", "count_flat_all_valid", "_fmm_shoot",
                          "_fmm_dagss", "count_labeled_flat_strong", "flat_return_closed",
                          "sese_block_counts_closed", "count_all_valid_flat_composition",
                          "everywhere_reducible_sequence"}
    assert set(definitions) == set(program["source_function_bindings"]) == expected_functions
    fingerprints, nested_count = {}, 0
    for name, reference in program["source_function_bindings"].items():
        node = definitions[name]
        fingerprints[name] = verified_function_fingerprint("everywhere PROGRAM", node, reference)
        nested = {child.name: child for child in ast.walk(node)
                  if isinstance(child, ast.FunctionDef) and child is not node}
        assert set(nested) == set(reference["nested"]), (name, "Nested source coverage changed")
        for nested_name, binding in reference["nested"].items():
            verified_function_fingerprint(name, nested[nested_name], binding)
            nested_count += 1
    assert nested_count == 7
    stages = ["operator_progress", "return_block_progress", "forest_cache_progress",
              "flat_memo_progress", "vall_shoot_progress", "dag_execution_progress", final_stage]
    refs, sources, producers = set(), {}, set()
    for stage_name in stages:
        stage = program[stage_name]
        assert set(stage["modules"]) == set(stage["source_sha256_by_module"])
        stage_refs = stage["positive_theorems"]
        assert stage_refs and len(stage_refs) == len(set(stage_refs))
        refs.update(stage_refs)
        producers.update(stage.get("complete_producers_locally", {}))
        for module, digest in stage["source_sha256_by_module"].items():
            assert module not in sources, (module, "Duplicate everywhere source")
            assert digest == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
            sources[module] = digest
    assert producers == expected_functions, "Incomplete actual producer coverage"
    required = {"standalone_everywhere_dag_source_literal_count",
                "standalone_everywhere_dag_source_dictionary_count",
                "standalone_everywhere_flat_strong_source_count",
                "standalone_everywhere_program_callback_models",
                "standalone_everywhere_program_run_models",
                "standalone_everywhere_program_dictionary_domain",
                "standalone_everywhere_program_sequence_models",
                "standalone_everywhere_program_empty_models",
                "standalone_everywhere_program_written_range",
                "standalone_everywhere_program_source_export"}
    required |= {"standalone_everywhere_selector_" + name
                 for name in ("vall", "blocks", "returns", "flat", "flat_strong", "unknown")}
    assert required <= refs, "Missing whole-program/count/selector proof clause"
    assert all("ReducibleFlow.Formal." + theorem in audited for theorem in refs), "Unaudited program theorem"
    stage = program[final_stage]
    assert stage["complete_top_level_ports_locally"] == 10 and stage["full_program_locally_closed"]
    assert stage["whole_dag_count_bridge_locally_closed"] and stage["no_finite_prefix_substitute"]
    assert stage["interpreter_certificate"] is False
    selectors = stage["complete_producers_locally"]["everywhere_reducible_sequence"]["literal_selectors"]
    assert set(selectors) == set(program["expected_catalogue_selectors"]) == {
        "labeled_strong_all_valid_headers", "sese_all_valid_blocks", "flat_plus_one_return",
        "flat_everywhere_reducible", "labeled_flat_strong"}
    assert set(selectors.values()) <= refs
    return {"status": "independently_verified_whole_mathematical_port", "program": program["program"],
            "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
            "program_source_sha256": program["reference_sha256"], "reference_functions": fingerprints,
            "top_level_functions_verified": 10, "nested_functions_bound": nested_count,
            "literal_selectors": selectors, "positive_theorems": sorted(refs),
            "source_sha256_by_module": sources, "whole_mathematical_program_verified": True,
            "cpython_interpreter_certificate": False,
            "scope": "All-order mathematical port of the actual producers, finite caches and all five literal selectors, including offsets, signed cutoffs, empty prefixes and unknown-name error. Not certification of the CPython interpreter or unrelated manuscript/entry obligations."}


def verified_standalone_cfg_whole(formal: Path, marker: dict, report: dict,
                                 registry: dict, audited: set[str]) -> dict | None:
    """Bind the independently accepted whole hand-written six-output program."""
    stage = registry.get("standalone_labeled_whole_program_progress")
    if stage is None:
        return None
    programs = [p for p in registry["standalone_program_obligations"]
                if p["program"] == "rfg_enum/labeled_reducible_cfgs.py"]
    assert len(programs) == 1
    program = programs[0]
    assert program["whole_program_progress_key"] == "standalone_labeled_whole_program_progress"
    assert program["whole_six_output_program_gate_closed"] and program["mathematical_program_port_closed"]
    assert stage["whole_six_output_program_gate_closed"] and not stage["cpython_interpreter_certification_claimed"]
    for field in ("actual_G3_pointed_count_and_all_cache_frames_proved", "actual_R2_complete_count_native_exports_proved",
                  "actual_ALL_six_signed_and_natural_outputs_proved", "actual_ALL_six_literal_selectors_proved",
                  "actual_WHOLE_zip_dictionary_and_all_keys_proved", "actual_integer_conversion_lossless_proved",
                  "actual_strong_wrapper_zero_third_nminusone_proved", "actual_compatibility_alias_proved",
                  "actual_cache_correctness_derived_not_assumed"):
        assert stage[field] is True, (field, "Incomplete actual program proof")
    path = formal.parents[1] / program["program"]
    assert file_digest(path) == program["reference_sha256"] == stage["reference_file_sha256"]
    tree = ast.parse(path.read_text(encoding="utf-8"))
    definitions = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    assert set(definitions) == set(stage["reference_functions"]) == {
        "reducible_labeled_system", "sequence_terms", "count_labeled_reducible_strong"}
    fingerprints = {name: verified_function_fingerprint("whole labeled PROGRAM", definitions[name], ref)
                    for name, ref in stage["reference_functions"].items()}
    nested = {node.name: node for node in ast.walk(definitions["reducible_labeled_system"])
              if isinstance(node, ast.FunctionDef) and node is not definitions["reducible_labeled_system"]}
    assert set(nested) == set(stage["reference_nested_functions"])
    for name, ref in stage["reference_nested_functions"].items():
        verified_function_fingerprint("whole labeled PROGRAM nested", nested[name], ref)
    assert set(stage["reference_constant_and_alias_assignments"]) == {"SEQUENCE_NAMES", "_reducible_labeled_system"}
    assert stage["G3_source_key_roles"] == ["vertices", "capacity"]
    assert stage["G3_internal_curried_axes"] == ["capacity", "vertices"]
    assert stage["G3_zero_row_literal"] == "EMPTY dictionary, not G2 singleton coefficient"
    assert stage["G3_subset_factor_literal"] == "Binomial(vertices-1,coVertices-1)"
    for name, ref in stage["reference_constant_and_alias_assignments"].items():
        nodes = [node for node in tree.body if isinstance(node, ast.Assign)
                 and any(isinstance(target, ast.Name) and target.id == name for target in node.targets)]
        assert len(nodes) == 1
        assert ref["ast_sha256"] in {hashlib.sha256(dump.encode()).hexdigest()
                                    for dump in normalized_function_dumps(nodes[0]).values()}
    names = ["labeled_reducible_cfgs", "labeled_reducible_single_source", "labeled_reducible_strong",
             "labeled_reducible_elections", "labeled_reducible_cfgs_single_sink", "labeled_reducible_ss_single_sink"]
    ids = ["A398465", "A394955", "A397470", "A397965", "A397655", "A397967"]
    assert stage["literal_sequence_names_in_order"] == names and stage["literal_assigned_entries_in_order"] == ids
    refs = stage["all_order_positive_theorems"]
    assert refs and len(refs) == len(set(refs))
    required = {"standalone_cfg_six_source_complete", "standalone_cfg_six_whole_literal_count",
                "standalone_cfg_six_whole_native_export", "standalone_cfg_six_signed_conversion_lossless",
                "standalone_cfg_output_dictionary_whole_count", "standalone_cfg_output_dictionary_whole_native_export",
                "standalone_cfg_output_dictionary_exact_keys", "standalone_cfg_output_dictionary_unique_keys",
                "standalone_cfg_sequence_terms_unknown", "standalone_cfg_whole_every_positive_offset",
                "standalone_cfg_whole_empty_program", "standalone_cfg_whole_empty_dictionary",
                "standalone_cfg_whole_strong_wrapper_native", "standalone_cfg_whole_compatibility_alias"}
    required |= {"standalone_cfg_whole_" + output + "_selector" for output in ("r", "s", "w", "T", "R2", "S2")}
    required |= {value for field, value in stage.items() if field.startswith("actual_") and isinstance(value, str)
                 and value.startswith("standalone_cfg_")}
    assert required <= set(refs), "Missing full labeled program proof clause"
    assert all("ReducibleFlow.Formal." + ref in audited for ref in refs)
    sources = dict(stage["source_sha256_by_module"])
    assert set(sources) == set(stage["modules"])
    for module, digest in stage["shared_source_sha256_by_module"].items():
        assert module not in sources
        sources[module] = digest
    for module, digest in sources.items():
        assert digest == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
    return {"status": "independently_verified_whole_mathematical_port", "program": program["program"],
            "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
            "program_source_sha256": stage["reference_file_sha256"], "reference_functions": fingerprints,
            "verified_entry_ids": ids, "literal_selectors": names, "positive_theorems": refs,
            "source_sha256_by_module": sources, "whole_six_output_program_verified": True,
            "remaining_outputs": [], "cpython_interpreter_certificate": False,
            "scope": "Entire actual six-output labeled CFG mathematical program, literal dictionary/selectors/offsets/casts/wrapper/alias; not CPython interpreter certification or the unsubmitted election programs."}


def verified_unassigned_family_certificates(formal: Path, marker: dict, report: dict,
                                          proposals: list, everywhere_port: dict | None) -> dict:
    """Bind the reviewed family to existing literal count/actual selector proofs.

    Assignment of an A-number is not a mathematical proof obligation. This
    adapter is restricted to the explicitly reviewed fixed-entry flat-strong
    family; it does not blanket-promote other unassigned counting foundations.
    """
    if everywhere_port is None:
        return {}
    key = "labeled_flat_strong"
    matches = [proposal for proposal in proposals if proposal["key"] == key]
    assert len(matches) == 1
    proposal = matches[0]
    assert proposal.get("oeis_id") in {None, "A398335"}, "Flat-strong A-number requires an explicit handoff review"
    assert proposal["name"] == (
        "Number of strongly connected digraphs on n labeled nodes that are acyclic after deleting node 1.")
    assert proposal["offset"] == 1 and proposal["prog_file"] == "everywhere_reducible.py"
    assert proposal["program_family"] == "everywhere_reducible"
    assert proposal["prog"] == [
        '(Python) everywhere_reducible_sequence("labeled_flat_strong", 20) # See Python link in A400123 for program code.']
    assert everywhere_port["verified_checkpoint"] == marker["commit"]
    assert everywhere_port["report_sha256"] == marker["report_sha256"]
    assert everywhere_port["whole_mathematical_program_verified"]
    assert everywhere_port["literal_selectors"][key] == "standalone_everywhere_selector_flat_strong"
    audit_path = formal / marker["evidence"] / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit_path) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit_path)
    refs = {"flat_strong_graph_data_graph", "flat_strong_data_graph_data", "flat_strong_data_bijection",
            "flat_strong_graph_weighted_count", "flat_strong_source_sink_formula",
            "flat_strong_number_formula", "flat_strong_number_one",
            "standalone_everywhere_flat_strong_singleton", "standalone_everywhere_flat_strong_query_models",
            "standalone_everywhere_flat_strong_source_count", "standalone_everywhere_selector_flat_strong",
            "standalone_everywhere_program_source_export"}
    assert all("ReducibleFlow.Formal." + ref in audited for ref in refs), "Unaudited flat-strong family proof"
    assert refs - {ref for ref in refs if ref.startswith("flat_strong_")} <= set(everywhere_port["positive_theorems"])
    for definition in ("FlatStrongGraph", "FlatStrongNumber", "standaloneEverywhereFlatStrongQuery",
                       "standaloneEverywhereProgramSequence"):
        assert "ReducibleFlow.Formal." + definition in audited, (definition, "Unaudited flat-strong definition")
    sources = dict(everywhere_port["source_sha256_by_module"])
    for module in ("FlatStrongStructure", "FlatStrongCounting"):
        digest = report["source_sha256"][module]
        assert file_digest(formal / (module + ".lean")) == digest
        assert module not in sources or sources[module] == digest
        sources[module] = digest
    core_path = formal.parents[1] / "rfg_enum/core.py"
    definitions = {node.name: node for node in ast.parse(core_path.read_text(encoding="utf-8")).body
                   if isinstance(node, ast.FunctionDef)}
    query = "lambda n: count_labeled_flat_strong(n)"
    verify_catalogue_query(core_path, {**proposal, "oeis_id": proposal.get("oeis_id")}, {"reference_query": query})
    fingerprints = {name: verified_function_fingerprint(key, definitions[name], {
        "ast_sha256": everywhere_port["reference_functions"][name]["function_ast_sha256"]})
        for name in ("count_labeled_flat_strong", "_fmm_dagss")}
    return {key: {
        "status": "independently_verified_closed", "entry_certificate_schema": "flat_strong_family_v1",
        "verified_checkpoint": marker["commit"], "report_sha256": marker["report_sha256"],
        "catalogue_key": key, "oeis_id": proposal.get("oeis_id"), "literal_name": proposal["name"],
        "literal_family": "FlatStrongGraph", "literal_number": "FlatStrongNumber", "offset": 1,
        "reference_query": query, "reference_functions": fingerprints,
        "reference_function": "count_labeled_flat_strong",
        "standalone_reviewed_functions_match": True,
        "native_query": "standaloneEverywhereFlatStrongQuery",
        "public_selector_theorem": "standalone_everywhere_selector_flat_strong",
        "positive_theorems": sorted(refs), "source_sha256_by_module": sources,
        "standalone_program_source_sha256": everywhere_port["program_source_sha256"],
        "standalone_everywhere_port_certificate": everywhere_port,
        "standalone_primary_port_certificate": None, "cpython_interpreter_certificate": False,
        "standalone_recurrence_equivalence_review": (
            "Exact fixed-entry FlatStrongGraph literal count, all positive orders, singleton, offset1, "
            "actual core count/DAG-source function bodies and complete public everywhere selector "
            "independently verified. The author-assigned A398335 is bound to this same family-keyed interface certificate; "
            "a subsequently edited OEIS definition requires a fresh correspondence check. No CPython certificate."),
        "scope": "Fixed entry is node 1, not a freely chosen or elected root. Loopless strongly connected labeled digraphs whose deletion of that entry is acyclic; positive n only, not the private n=0 helper."}}


def verified_entry_certificates(formal: Path, marker: dict, report: dict, proposals: list) -> dict:
    registry_path = formal / "OEIS_EXTENSION_LEDGER.json"
    manifest_path = formal / marker["evidence"] / "source_manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8-sig"))
    expected = manifest["enum_paper/formal/OEIS_EXTENSION_LEDGER.json"]
    assert file_digest(registry_path) == expected, "Entry registry changed after integration"
    registry = json.loads(registry_path.read_text(encoding="utf-8"))
    rows = {row["id"]: row for row in registry["rows"]}
    by_id = {p["oeis_id"]: p for p in proposals if p.get("oeis_id")}
    # Later assignments reuse reviewed family-keyed certificates. Preserve the
    # 24 independently checked payloads and checkpoint-bound registry verbatim.
    # Import here because the valid-header reviewer uses this module's helpers.
    from rfg_enum.oeis_valid_header_proofs import REVIEWED_ASSIGNMENTS
    from rfg_enum.oeis_unlabeled_program_proofs import REVIEWED_ASSIGNMENTS as UNLABELED_ASSIGNMENTS
    reviewed_assignments = {"labeled_flat_strong": "A398335", **{
        key: review["oeis_id"] for key, review in REVIEWED_ASSIGNMENTS.items()}, **{
        key: review['oeis_id'] for key, review in UNLABELED_ASSIGNMENTS.items()}}
    supplemental = set()
    for proposal in proposals:
        if proposal["key"] in reviewed_assignments and proposal.get("oeis_id"):
            assert proposal["oeis_id"] == reviewed_assignments[proposal["key"]], "Unreviewed family assignment"
            supplemental.add(proposal["oeis_id"])
    assert supplemental <= set(reviewed_assignments.values())
    assert len(rows) == len(registry["rows"]) == 24 and set(rows) == set(by_id) - supplemental
    audit_source = formal / marker["evidence"] / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit_source) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit_source)
    standalone_primary = verified_standalone_cfg_primary(formal, marker, report, registry, audited)
    standalone_whole = verified_standalone_cfg_whole(formal, marker, report, registry, audited)
    standalone_everywhere = verified_standalone_everywhere(formal, marker, report, registry, audited)
    core_path = formal.parents[1] / "rfg_enum/core.py"
    definitions = {node.name: node for node in ast.parse(core_path.read_text(encoding="utf-8")).body
                   if isinstance(node, ast.FunctionDef)}
    certified = {}
    for aid, row in rows.items():
        certificate = row.get("lean_certificate")
        if not certificate:
            continue
        pending_vall_certificate = (aid in {"A400123", "A400559"}
                                    and row["extension_closure_status"] == "open_exact_entry_review"
                                    and certificate.get("proof_state") == "proved locally; independent checkpoint pending")
        assert row["extension_closure_status"] in {
            "proved_native_entry_certificate_pending_checkpoint", "independently_verified_closed",
            "closed_native_entry_certificate", "proved_native_entry_certificate_pending_independent_checkpoint"
        } or pending_vall_certificate, (aid, "Unrecognized certificate state")
        proposal = by_id[aid]
        assert row["catalogue_key"] == proposal["key"]
        assert row["entry_definition_from_author_handoff"] == proposal["name"], (aid, "Definition changed")
        assert row["local_offset"] == proposal["offset"], (aid, "Offset changed")
        assert certificate["reference_query"] == row["staged_core_query"]
        refs = list(certificate["all_order_positive_theorems"])
        refs += certificate.get("shared_production_theorems", [])
        refs += certificate.get("formal_formula_theorems", [])
        assert refs and len(refs) == len(set(refs)), (aid, "Empty/duplicate theorem map")
        for theorem in refs:
            assert "ReducibleFlow.Formal." + theorem in audited, (aid, theorem, "Unaudited")
        node = reference_function_node(certificate["reference_query"], definitions)
        if isinstance(certificate["reference_function"], dict):
            # Series certificates include exact factorial normalization and
            # bounded fixed-point extraction. These clauses remain mandatory.
            schema = "flat_series_v1"
            required = [certificate[field] for field in (
                "count_theorem", "native_query_theorem", "native_table_getter", "bounded_formula_getter",
                "coefficient_normalization", "two_native_routes_equal", "offset_proof")]
            required += certificate["label_size_proofs"]
            sources = certificate["source_sha256_by_module"]
            references = {node.name: certificate["reference_function"]}
            assert certificate["no_finite_prefix_substitute"]
        elif aid in {"A400123", "A400559"}:
            # Stored-vector Vall certificates include the actual guarded
            # composition/update loops, all-order integrality and exact
            # literal family inverses. A still-partial manuscript row may
            # have unrelated displayed-coefficient clauses left to prove.
            schema = "vall_polynomial_v1"
            assert certificate["reference_function"] == node.name
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["loops"] is False and certificate["no_cpython_execution_claim"]
            assert certificate["public_standalone_program_gate_closed"] is False
            required = [certificate[field] for field in (
                "whole_source_count_proof", "native_query_theorem", "complete_table_theorem",
                "table_getter_theorem", "reference_index_proof", "named_query_proof", "offset_proof")]
            required.append(certificate["internal_zero_export"]["proof"])
            assert certificate["internal_zero_export"]["value"] == (1 if aid == "A400123" else 0)
            production = {"sese_polynomial_block_table_count", "sese_polynomial_block_count_table_getter",
                          "sese_polynomial_vall_table_count", "sese_polynomial_vall_count_table_getter",
                          "sese_polynomial_normalized_blocks_models"}
            formulas = {"sese_original_rational_block_equation", "sese_original_rational_vall_equation",
                        "sese_rational_coefficient_system_unique"}
            assert production <= set(certificate["shared_production_theorems"])
            assert formulas <= set(certificate["formal_formula_theorems"])
            required += sorted(production | formulas)
            for theorem in ("sese_polynomial_block_integer_extraction", "sese_polynomial_vall_integer_extraction"):
                assert "ReducibleFlow.Formal." + theorem in audited, (aid, "Missing integrality proof")
            if aid == "A400559":
                required += [certificate["complete_published_table_proof"], certificate["published_index_proof"]]
                assert "ReducibleFlow.Formal." + certificate["published_table"] in audited
            sources = certificate["source_sha256_by_module"]
            assert set(sources) == set(certificate["source_modules"])
            references = {node.name: certificate["reference_function_body"]}
            record = certificate["reference_catalogue_record"]
            assert (record["key"], record["assigned_id"], record["offset"], record["literal_name"]) == (
                proposal["key"], aid, proposal["offset"], proposal["name"])
            # Bind the actual current catalogue lambda, including its index,
            # rather than trusting only the called function's fingerprint.
            matching_queries = catalogue_query_nodes(core_path, proposal["key"])
            assert len(matching_queries) == 1
            assert record["query_ast_sha256"] in {
                hashlib.sha256(dump.encode()).hexdigest()
                for dump in normalized_function_dumps(matching_queries[0]).values()}
        elif aid == "A396110":
            # Outside-paper unrestricted reachability is a different literal
            # family from HU-reducible CFGs. Require its entire reachable-set
            # decomposition, free-edge count, signed recurrence and native port.
            schema = "general_rooted_v1"
            assert certificate["reference_function"] == node.name == "count_labeled_cfgs"
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["entry_node"] == 1
            assert all(certificate[flag] is False for flag in ("single_sink", "dag", "loops"))
            assert certificate["internal_zero_export"] == certificate["offset_value"] == 1
            assert certificate["no_cpython_execution_claim"] and certificate["no_open_vall_or_tower_dependency"]
            assert certificate["no_assumed_evaluator_or_callback_correctness"]
            assert certificate["separate_standalone_program_not_closed"]
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_size_count_proof", "exact_free_edge_count_proof",
                "literal_count_proof", "native_query_theorem", "arbitrary_frame_count_proof",
                "complete_table_theorem", "table_getter_theorem", "reference_index_proof",
                "actual_core_query_proof", "literal_catalogue_name_proof", "offset_proof",
                "recurrence_proof", "fuel_correctness_proof", "full_signed_evaluator_model")]
            required += ["general_loopless_graph_cardinality", "general_root_reachable_fiber_count",
                         "general_rooted_cfg_count_by_size", "a396110_native_table_length",
                         "a396110_empty_export"]
            semantics = certificate["reference_semantics"]
            assert semantics["kind"] == "unrestricted root-reachable loopless LABELED digraphs"
            assert semantics["no_HU_reducibility_condition"] is True
            assert all(semantics[flag] is False for flag in ("single_sink", "dag", "loops"))
            assert semantics["full_graph_count"] == "2^(n*(n-1))"
            assert semantics["complement_free_edge_multiplier"] == "2^((n-k)*(n-1))"
            assert semantics["bootstrap_zero"] == 1 and semantics["positive_index"] == "n-1"
            assert semantics["positive_table_sizes"] == "1..bound"
            assert semantics["no_labeled_power_of_two_capacity"] is True
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            assert set(sources) == {"OeisBaselineFamilies", "GeneralRootReachableEdges",
                "GeneralRootReachableBijection", "GeneralRootReachableCounts",
                "GeneralRootReachableSizeFormula", "GeneralRootReachableNative", "OeisGeneralRootedExports"}
            shared_sources = certificate["shared_source_modules"]
            assert {item["module"] for item in shared_sources} == {"RootAnchorSubsetGrouping",
                "SelectedCounting", "IntegerSums", "SubsetCounting", "FiniteLabeling", "TaggedPredicateCounting"}
            for item in shared_sources:
                assert item["module"] not in sources
                sources[item["module"]] = item["source_sha256"]
            references = certificate["reference_functions"]
            assert set(references) == {"_itilda", "count_labeled_cfgs"}
            assert references[node.name] == certificate["reference_function_body"]
            shared = certificate["shared_evaluator_proofs"]
            assert {"root_anchor_integer_size_sum", "oeis_baseline_simple_rooted_isomorphism_iff"} <= set(shared)
            for theorem in shared:
                assert "ReducibleFlow.Formal." + theorem in audited, (aid, "Unaudited unrestricted dependency")
                assert theorem not in refs, (aid, "Duplicate unrestricted dependency")
                refs.append(theorem)
            required += shared
            assert set(certificate["both_family_inverse_proofs"]) == {
                "general_root_reachable_join_split", "general_root_reachable_split_join",
                "general_loopless_free_bits_join_split", "general_loopless_free_bits_split_join",
                "general_root_reachable_tag_fiber_join_split", "general_root_reachable_tag_fiber_split_join"}
            assert "ReducibleFlow.Formal." + certificate["actual_core_native_query"] in audited
            verify_catalogue_query(core_path, proposal, certificate)
        elif aid == "A396136":
            # Both fixed endpoints are retained. This is not a degree-zero
            # source/sink family and does not impose HU reducibility.
            schema = "general_entry_exit_v1"
            assert certificate["reference_function"] == node.name == "count_labeled_cfgs"
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["single_sink"] is True
            assert certificate["dag"] is False and certificate["loops"] is False
            assert certificate["entry_exit_distinct_for_n_ge_two"] is True
            assert certificate["offset_value"] == 1
            assert certificate["no_cpython_execution_claim"] and certificate["no_open_vall_or_tower_dependency"]
            assert certificate["no_assumed_evaluator_or_callback_correctness"]
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_size_count_proof", "complete_complement_count_proof",
                "literal_count_proof", "native_query_theorem", "arbitrary_frame_count_proof",
                "complete_table_theorem", "table_getter_theorem", "reference_index_proof",
                "actual_core_query_proof", "literal_catalogue_name_proof", "offset_proof",
                "recurrence_proof", "fuel_correctness_proof", "full_signed_evaluator_model",
                "internal_zero_export", "singleton_literal_count_proof", "two_vertex_boundary_proof")]
            required += ["general_entry_exit_reachable_fiber_count", "general_entry_exit_cfg_count_by_size",
                         "entry_exit_subset_integer_size_sum", "a396136_native_table_length"]
            for field, expected_proofs in (
                ("both_actual_fiber_inverse_proofs", {"general_entry_exit_tag_fiber_join_split",
                                                     "general_entry_exit_tag_fiber_split_join"}),
                ("both_two_anchor_inverse_proofs", {"entry_exit_subset_extension_restriction",
                                                   "entry_exit_subset_restriction_extension"})):
                assert len(certificate[field]) == 2 and set(certificate[field]) == expected_proofs
                required += certificate[field]
            assert set(certificate["both_family_inverse_proofs"]) == {
                "general_entry_exit_reachable_join_split", "general_entry_exit_reachable_split_join"}
            semantics = certificate["reference_semantics"]
            assert all(semantics[flag] is True for flag in ("no_HU_reducibility_condition",
                "no_acyclicity_condition", "no_source_or_sink_degree_restriction",
                "selected_to_complement_edges_absent"))
            assert semantics["itilda_callback"] == "generalRootedEvaluate, whose full signed literal count model is proved"
            assert semantics["lambda_callback"] == "generalPooledEvaluate, whose full signed literal count model and both reversal readings are proved"
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            assert set(sources) == {"GeneralEntryExitFamilies", "GeneralEntryExitReachableJoin",
                "GeneralEntryExitReachableSplit", "GeneralEntryExitReachableBijection",
                "GeneralEntryExitReachableCounts", "GeneralEntryExitSubsetGrouping", "GeneralEntryExitSizeFormula",
                "GeneralEntryExitNative", "OeisGeneralEntryExitExports"}
            shared_sources = certificate["shared_source_modules"]
            assert {item["module"] for item in shared_sources} == {"OeisBaselineFamilies",
                "GeneralRootReachableNative", "GeneralRootReachableBijection", "GeneralPooledReachableNative",
                "GeneralPooledCoReachNative", "RootAnchorSubsetGrouping", "DoublyPointedLabels",
                "SelectedCounting", "IntegerSums", "SubsetCounting", "TaggedPredicateCounting"}
            for item in shared_sources:
                assert item["module"] not in sources
                sources[item["module"]] = item["source_sha256"]
            references = certificate["reference_functions"]
            assert set(references) == {"count_labeled_cfgs", "_sssink", "_itilda", "_lam"}
            shared = certificate["shared_evaluator_proofs"]
            assert {"general_rooted_evaluate_model", "general_pooled_evaluate_model",
                    "general_pooled_co_cfg_count", "general_pooled_cfg_reverse_roundtrip",
                    "general_pooled_co_cfg_reverse_roundtrip"} <= set(shared)
            for theorem in shared:
                assert "ReducibleFlow.Formal." + theorem in audited, (aid, "Unaudited entry/exit dependency")
                if theorem not in refs:
                    refs.append(theorem)
            required += shared
            assert "ReducibleFlow.Formal." + certificate["actual_core_native_query"] in audited
            verify_catalogue_query(core_path, proposal, certificate)
        elif aid == "A396854":
            # Unrestricted rooted graphs with all loops: certify the entire
            # quotient count, factorial/Fraction normalization and actual
            # monotone-cache/native selector, not just a numerical prefix.
            schema = "unrestricted_root_orbit_v1"
            assert certificate["reference_function"] == node.name == "count_nonisomorphic_cfgs"
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["single_sink"] is False and certificate["dag"] is False
            assert certificate["loops"] is True and certificate["offset_value"] == 2
            assert certificate["core_empty_value"] == 1 and certificate["internal_empty_value"] == 0
            assert certificate["all_original_claims_preserved"] and certificate["whole_native_count_and_export_proved"]
            assert certificate["no_CPython_certification"] is True
            assert certificate["standalone_program_port_equivalence_closed"] is False
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_size_count_proof", "whole_signed_graph_count_proof",
                "whole_native_profile_count_proof", "whole_Burnside_divisibility_proof",
                "whole_unlabeled_Fraction_count_proof", "every_Fraction_integral_proof",
                "whole_to_ints_original_graph_count_proof", "literal_count_proof", "native_query_theorem",
                "arbitrary_frame_count_proof", "cached_query_theorem", "cache_execution_theorem",
                "cache_prefix_theorem", "cache_other_flag_theorem", "native_table_length_theorem",
                "complete_native_table_theorem", "native_table_getter_theorem", "core_native_query_theorem",
                "actual_core_flag_selector_theorem", "name_export_theorem", "internal_zero_export",
                "core_empty_export", "offset_proof", "singleton_literal_count_proof")]
            required += ["entry_reach_action_orbit_relation", "entry_reach_normalized_isomorphic",
                         "entry_reach_whole_rooted_orbit_count", "a396854_wrong_dag_loops_rejected",
                         "a396854_distinct_single_sink_selector"]
            # These typed LabelIso definitions contain BOTH inverse proofs;
            # they replace the separate theorem pairs used by earlier schemas.
            assert certificate["both_whole_graph_quotient_inverse_maps"] == "entryReachOrbitRootedLabels"
            assert certificate["both_singleton_inverse_maps"] == "singletonEntryOrbitBoolLabels"
            for field in ("both_whole_graph_quotient_inverse_maps", "both_singleton_inverse_maps",
                          "actual_core_native_query", "actual_cached_native_query"):
                assert "ReducibleFlow.Formal." + certificate[field] in audited, (aid, "Unaudited quotient/cache definition")
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            assert set(sources) == {"PointedRootReachEntrySeries", "PointedRootReachEntryCache",
                                   "PointedRootReachSingletonCounts", "OeisPointedRootReachExports"}
            shared_sources = certificate["shared_source_modules"]
            assert {item["module"] for item in shared_sources} == {"PointedRootReachUnlabeledSource",
                "PointedRootReachNativeBurnside", "PointedRootReachBurnsideCounts", "PointedRootReachOrbitBijection",
                "PointedRootReachOrbitAction", "PointedRootReachNativeCounts", "PointedRootReachProfileCounts",
                "PointedRootReachProfileProducts", "PointedRootReachRelabeling", "PointedRootReachSubsetCounts",
                "PointedDiscreteNativeCounts", "PointedStrongCiProduct", "StrongCiSourceCounts",
                "GgfSourceConvolutionObservation", "GraphIso", "LoopEncoding", "FiniteWeightedObservationExt",
                "RationalSeriesNormalization"}
            for item in shared_sources:
                assert item["module"] not in sources
                sources[item["module"]] = item["source_sha256"]
            references = certificate["reference_functions"]
            assert set(references) == {"_mul_ggf", "_inv_ggf", "_cross", "_graph_ci", "_permcount", "_parts",
                "_prim_log", "_log_ci", "_mobius", "_neg_ci", "_point_ci", "_mul_ci", "_pointed_initially",
                "_doubly_pointed", "_init_finally_v", "_unlabeled_ogf", "_ser_log", "_ser_exp", "_euler_ogf",
                "_inv_euler_ogf", "_to_ints", "count_nonisomorphic_cfgs", "_monotone_cache", "_digraph_algebra",
                "_partitions"}
            verify_catalogue_query(core_path, proposal, certificate)
        elif aid in {"A398207", "A398256"}:
            # Actual Euler input, Fraction integrality, ordered physical
            # endpoints and complete cache execution are distinct gates.
            schema = "unrestricted_endpoint_orbit_v1"
            looped = aid == "A398256"
            assert certificate["reference_function"] == node.name == "count_nonisomorphic_cfgs"
            assert certificate["literal_family"] == "OeisPairedEndpointFamily"
            assert certificate["literal_number"] == aid + "EntryNumber"
            assert certificate["native_query"] == certificate["actual_core_native_query"] == aid + "Native"
            assert certificate["native_table"] == aid + "PositiveNativeTable"
            assert certificate["actual_cached_native_query"] == aid + "CachedQuery"
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["single_sink"] is True and certificate["dag"] is False
            assert certificate["loops"] is looped and certificate["offset_value"] == (2 if looped else 1)
            assert certificate["core_empty_value"] == certificate["internal_empty_value"] == 1
            assert certificate["reference_producer"] == "_doubly_pointed"
            assert certificate["reference_producer_decorator"] == "_monotone_cache"
            assert certificate["isomorphism_convention"] == (
                "ENTIRE GraphIso classes preserving ordered physical entry/exit roles; coincidence only n1")
            assert certificate["all_original_claims_preserved"] and certificate["whole_native_count_and_export_proved"]
            assert certificate["actual_cycle_index_producer_port_closed"] is True
            assert certificate["no_CPython_certification"] is True
            assert certificate["standalone_program_port_equivalence_closed"] is False
            # The original class formula was certified in an earlier batch;
            # this certificate names it outside the new positive-proof list.
            original_formula = certificate["whole_original_profile_class_formula"]
            assert original_formula == "endpoint_entire_doubly_pointed_profile_class_formula"
            assert "ReducibleFlow.Formal." + original_formula in audited
            if original_formula not in refs:
                refs.append(original_formula)
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_size_count_proof", "whole_original_profile_class_formula",
                "whole_Burnside_divisibility_proof", "whole_unlabeled_Fraction_count_proof",
                "whole_actual_producer_native_models", "genuine_Strong_integral_input_proof",
                "lossless_Strong_integer_input_proof", "every_Fraction_integral_proof",
                "whole_to_ints_original_graph_count_proof", "literal_count_proof", "native_query_theorem",
                "arbitrary_frame_count_proof", "cached_query_theorem", "cache_execution_theorem",
                "cache_prefix_theorem", "cache_other_flag_theorem", "cache_longer_reuse_theorem",
                "cache_full_recompute_theorem", "native_table_length_theorem", "complete_native_table_theorem",
                "native_table_getter_theorem", "entire_producer_native_table_theorem", "core_native_query_theorem",
                "actual_core_flag_selector_theorem", "name_export_theorem", "literal_empty_family_proof",
                "core_empty_export", "offset_proof", "singleton_literal_count_proof")]
            required += ["paired_endpoint_action_orbit_relation", "paired_endpoint_whole_isomorphism_orbit_count",
                         "paired_endpoint_entire_literal_formula_integral",
                         "positive_strong_set_whole_Euler_count_identity",
                         "python_positive_strong_set_Euler_whole_native_models",
                         "python_strong_integer_input_Euler_whole_models",
                         "python_doubly_pointed_whole_public_native_getter",
                         "python_doubly_pointed_empty_native_getter", "python_doubly_pointed_singleton_native_getter",
                         "oeis_paired_endpoint_whole_literal_distinct_count",
                         "oeis_paired_endpoint_actual_whole_native_count"]
            prefix = aid.lower()
            for field, suffix in (("native_query_theorem", "whole_native_export"),
                                  ("cached_query_theorem", "actual_cached_native_export"),
                                  ("offset_proof", "offset_one"),
                                  ("singleton_literal_count_proof", "literal_singleton_count"),
                                  ("core_empty_export", "core_empty_query"),
                                  ("actual_core_flag_selector_theorem", "literal_core_flag_selector"),
                                  ("name_export_theorem", "literal_name_selector")):
                assert certificate[field] == prefix + "_" + suffix
            # Typed LabelIso definitions contain both round-trip proofs.
            assert certificate["both_whole_graph_quotient_inverse_maps"] == "pairedEndpointOrbitClassLabels"
            assert certificate["both_singleton_rooted_inverse_maps"] == "coincidentEndpointSingletonRootedLabels"
            assert certificate["both_singleton_inverse_maps"] == (
                "singletonEntryOrbitBoolLabels" if looped else "singletonLooplessRootedUnitLabels")
            for field in ("both_whole_graph_quotient_inverse_maps", "both_singleton_rooted_inverse_maps",
                          "both_singleton_inverse_maps", "actual_cached_native_query"):
                assert "ReducibleFlow.Formal." + certificate[field] in audited, (aid, "Unaudited quotient/cache definition")
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            assert set(sources) == {"OeisPairedEndpointFamilies", "DoublyPointedEntryCache", "OeisPairedEndpointExports"}
            shared_sources = certificate["shared_source_modules"]
            assert {item["module"] for item in shared_sources} == {
                "EndpointNativeTableModels", "PythonDoublyPointedOperands", "StrongOrdinaryBurnsideIntegral",
                "PythonDoublyPointedOutput", "PairedEndpointGraphAction", "PairedEndpointFixedBijection",
                "PairedEndpointOrbitQuotient", "PairedEndpointBurnsideCounts", "PairedEndpointProfileBurnside",
                "RationalDivisorReindexing", "RationalMobiusEulerInversion", "IntegerExponentialInverse",
                "StrongPrimitiveOrdinarySeries", "PositiveStrongSetEulerNative", "PointedRootReachSingletonCounts",
                "PointedRootReachEntryCache", "PointedRootReachEntrySeries", "OeisPointedRootReachExports",
                "RootExitGraphBurnsideModel", "RootExitIsomorphism", "RootedGraphBurnsideModel", "LoopEncoding",
                "FiniteGroupBurnside", "PythonDigraphAlgebra", "PythonDigraphStrongModels", "PythonDigraphInverseModels",
                "PythonGraphCiSource", "EndpointSignedCorrection", "EndpointOrdinaryTraceProducts",
                "EndpointProfileInverseIdentities", "EndpointCiGgfProfileModels", "OrdinaryEulerSourcePorts",
                "PointedRootReachUnlabeledSource", "RationalSeriesNormalization", "FiniteCounting", "GraphIso"}
            for item in shared_sources:
                assert item["module"] not in sources, (aid, "Duplicate proof source")
                sources[item["module"]] = item["source_sha256"]
            references = certificate["reference_functions"]
            assert set(references) == {"_mul_ggf", "_inv_ggf", "_cross", "_graph_ci", "_permcount", "_parts",
                "_prim_log", "_log_ci", "_mobius", "_neg_ci", "_point_ci", "_mul_ci", "_pointed_initially",
                "_doubly_pointed", "_init_finally_v", "_unlabeled_ogf", "_ser_log", "_ser_exp", "_euler_ogf",
                "_inv_euler_ogf", "_to_ints", "count_nonisomorphic_cfgs", "_monotone_cache", "_digraph_algebra",
                "_partitions"}
            # This batch stores the AST fingerprint in reference_functions;
            # reference_function_body is its separately bound semantic note.
            assert certificate["reference_function_body"] == (
                f"dag=False/single_sink=True/loops={looped}; n0 returns1, positive n selects actual "
                "@_monotone_cache(_doubly_pointed)(n,loops)[n]; full original producer and all per-loop cache histories proved")
            verify_catalogue_query(core_path, proposal, certificate)
        elif aid == "A398257":
            # Unpointed degree-zero endpoints are not the distinguished
            # reachability roles of A398207/A398256. Endpoint loops, both
            # small-order corrections and chronological caches are explicit.
            schema = "unrestricted_degree_endpoint_v1"
            assert certificate["reference_function"] == node.name == "count_nonisomorphic_single_source"
            assert certificate["literal_family"] == "OeisDegreeSourceSinkFamily"
            assert certificate["literal_number"] == "A398257EntryNumber"
            assert certificate["native_query"] == certificate["actual_core_native_query"] == "A398257Native"
            assert certificate["native_table"] == "A398257PositiveNativeTable"
            assert certificate["complete_native_table"] == "A398257NativeTable"
            assert certificate["actual_cached_native_query"] == "A398257CachedQuery"
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["single_sink"] is True and certificate["dag"] is False and certificate["loops"] is True
            assert certificate["offset_value"] == certificate["two_vertex_value"] == 1
            assert certificate["literal_empty_value"] == 0
            assert certificate["core_empty_value"] == certificate["internal_empty_value"] == 1
            assert certificate["reference_producer"] == "_init_finally_v"
            assert certificate["reference_producer_decorator"] == "_monotone_cache"
            assert certificate["isomorphism_convention"] == (
                "ENTIRE unpointed plain GraphIso quotient; structurally unique source/sink; both literal graph/quotient inverses preserve ALL edges")
            assert certificate["all_original_claims_preserved"] and certificate["whole_native_count_and_export_proved"]
            assert certificate["actual_cycle_index_producer_port_closed"] is True
            assert certificate["no_CPython_certification"] is True
            assert certificate["standalone_program_port_equivalence_closed"] is False
            shared_formulas = {
                "whole_original_profile_class_formula": "degree_source_sink_whole_profile_class_five_placement_count",
                "whole_original_shifted_profile_class_formula": "degree_source_sink_whole_profile_class_shifted_formula",
                "whole_original_ordinary_count_formula": "degree_endpoint_whole_ordinary_literal_corrections"}
            for field, theorem in shared_formulas.items():
                assert certificate[field] == theorem and "ReducibleFlow.Formal." + theorem in audited
                if theorem not in refs:
                    refs.append(theorem)
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_size_count_proof", "whole_Burnside_divisibility_proof",
                "whole_unlabeled_Fraction_count_proof", "whole_actual_producer_native_models",
                "actual_shift_inverse_all_keys_proof", "actual_nested_GGF_count_models",
                "actual_negative_inverse_Euler_Strong_Euler_model", "actual_Cauchy_count_models",
                "actual_singleton_correction_proof", "actual_two_vertex_correction_proof",
                "every_Fraction_integral_proof", "lossless_to_ints_proof",
                "whole_to_ints_original_graph_count_proof", "literal_count_proof", "whole_literal_quotient_count_proof",
                "native_query_theorem", "arbitrary_frame_count_proof", "cached_query_theorem",
                "cache_execution_theorem", "cache_chronological_execution_theorem", "cache_chronological_query_theorem",
                "cache_prefix_theorem", "cache_other_flag_theorem", "cache_longer_reuse_theorem",
                "cache_full_recompute_theorem", "native_table_length_theorem", "complete_native_table_theorem",
                "native_table_getter_theorem", "entire_producer_native_table_theorem", "core_native_query_theorem",
                "actual_core_flag_selector_theorem", "name_export_theorem", "literal_empty_family_proof",
                "core_empty_export", "offset_proof", "singleton_literal_count_proof", "two_vertex_literal_count_proof",
                "two_vertex_native_proof", "endpoint_loops_forbidden_proof", "ordinary_normalized_entry_proof")]
            required += list(shared_formulas.values())
            required += ["degree_source_sink_action_orbit_plain_relation", "degree_source_sink_coincidence_only_singleton",
                         "degree_source_sink_entire_literal_formula_integral",
                         "positive_strong_set_whole_Euler_count_identity", "fixed_root_whole_class_normalization_integer",
                         "python_degree_endpoint_whole_cache_bound_independence",
                         "python_degree_endpoint_whole_public_native_getter", "python_degree_endpoint_empty_native_getter"]
            for field, suffix in (("native_query_theorem", "whole_native_export"),
                                  ("cached_query_theorem", "actual_cached_native_export"),
                                  ("offset_proof", "offset_one"),
                                  ("singleton_literal_count_proof", "literal_singleton_count"),
                                  ("two_vertex_literal_count_proof", "literal_two_count"),
                                  ("two_vertex_native_proof", "two_native"),
                                  ("core_empty_export", "core_empty_query"),
                                  ("actual_core_flag_selector_theorem", "literal_core_flag_selector"),
                                  ("name_export_theorem", "literal_name_selector")):
                assert certificate[field] == "a398257_" + suffix
            inverse_definitions = {
                "both_whole_graph_quotient_inverse_maps": "degreeSourceSinkActionOrbitLabels",
                "both_literal_graph_inverse_maps": "oeisDegreeSourceSinkLiteralGraphLabels",
                "both_literal_quotient_inverse_maps": "oeisDegreeSourceSinkLiteralOrbitLabels",
                "both_singleton_inverse_maps": "degreeSourceSinkSingletonUnitLabels",
                "both_two_vertex_inverse_maps": "degreeSourceSinkTwoUnitLabels"}
            for field, definition in inverse_definitions.items():
                assert certificate[field] == definition and "ReducibleFlow.Formal." + definition in audited
            for field in ("complete_native_table", "actual_cached_native_query"):
                assert "ReducibleFlow.Formal." + certificate[field] in audited
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            assert set(sources) == {"OeisDegreeSourceSinkFamilies", "DegreeSourceSinkEntryCache",
                                   "DegreeSourceSinkTwoBoundary", "OeisDegreeSourceSinkExports"}
            shared_sources = certificate["shared_source_modules"]
            assert {"FixedRootCiShiftLaws", "DegreeEndpointShiftedCorrection", "FixedRootOrdinaryTrace",
                    "DegreeEndpointOrdinaryFormula", "PythonDegreeEndpointOperands", "PythonDegreeEndpointFraction",
                    "DegreeSourceSinkBurnside", "DegreeSourceSinkProfileBurnside", "PythonDegreeEndpointOutput",
                    "DegreeEndpointFivePlacementComposition", "FixedRootClassNormalization", "ShiftCiSourceExecution",
                    "ShiftCiActualInverseBridge", "ShiftCiFixedRootCountModels", "DegreeSourceSinkFamilies",
                    "DegreeSourceSinkFixedCounts", "DegreeSourceSinkSignedCounts", "PositiveStrongSetEulerNative"} <= {
                        item["module"] for item in shared_sources}
            for item in shared_sources:
                assert item["module"] not in sources, (aid, "Duplicate proof source")
                sources[item["module"]] = item["source_sha256"]
            references = certificate["reference_functions"]
            assert set(references) == {"_mul_ggf", "_inv_ggf", "_cross", "_graph_ci", "_permcount", "_parts",
                "_prim_log", "_log_ci", "_mobius", "_neg_ci", "_point_ci", "_mul_ci", "_pointed_initially",
                "_doubly_pointed", "_init_finally_v", "_unlabeled_ogf", "_ser_log", "_ser_exp", "_euler_ogf",
                "_inv_euler_ogf", "_to_ints", "count_nonisomorphic_cfgs", "_monotone_cache", "_digraph_algebra",
                "_partitions", "_shift_ci", "count_nonisomorphic_single_source", "_initially_v"}
            assert certificate["reference_function_body"] == (
                "single_sink=True/dag=False/loops=True; n0 returns1, positive n selects actual "
                "@_monotone_cache(_init_finally_v)(n,loops)[n]; ENTIRE original actual producer and every chronological/per-loop cache history proved")
            verify_catalogue_query(core_path, proposal, certificate)
        elif aid in {"A397968", "A398796", "A399036", "A399037"}:
            # Complete literal quotient inverses, fixed-point models and
            # factorial divisibility are mandatory, not just a Burnside sum.
            schema = "unlabeled_orbit_v1"
            rooted = aid in {"A397968", "A398796"}
            assert certificate["reference_function"] == node.name
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["loops"] is (aid == "A398796")
            if aid == "A399037":
                assert certificate["single_sink"] == "not a parameter"
            else:
                assert certificate["single_sink"] is False
            assert certificate["no_cpython_execution_claim"] and certificate["no_open_vall_or_tower_dependency"]
            assert certificate["no_assumed_evaluator_or_callback_correctness"]
            assert certificate["separate_standalone_program_not_closed"]
            assert certificate["internal_zero_export"] == 1
            assert certificate["offset_value"] == (2 if aid == "A398796" else 1)
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_orbit_count_proof", "literal_count_proof",
                "native_query_theorem", "complete_table_theorem", "table_getter_theorem",
                "reference_index_proof", "actual_core_query_proof", "literal_catalogue_name_proof", "offset_proof")]
            semantics = certificate["reference_semantics"]
            prefix = "oeis_rooted" if rooted else "oeis_source_strong"
            required += [prefix + "_orbit_numerator_exact", prefix + "_orbit_remainder_zero",
                         prefix + "_partition_sum_model"]
            assert semantics["divmod_remainder_proof"] == prefix + "_orbit_remainder_zero"
            assert semantics["kind"] == ("R" if rooted else "S" if aid == "A399036" else "W")
            assert semantics["fixed_vertices"] == 1 and semantics["non_entry_cycle_partition_mass"] == "n-1"
            assert semantics["positive_index"] == "n-1" and semantics["positive_table_sizes"] == "1..bound"
            assert semantics["loop_flag"] is certificate["loops"]
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            assert set(sources) == ({"OeisRootedOrbitFamilies", "OeisRootedOrbitArithmetic",
                                      "OeisRootedOrbitBurnside", "OeisRootedOrbitExports"} if rooted else
                                     {"OeisSourceStrongOrbitFamilies", "OeisSourceStrongOrbitBurnside",
                                      "OeisSourceStrongOrbitExports"})
            references = certificate["reference_functions"]
            common = {"_partitions", "_parts", "_permcount", "_ms_subs", "_ms_choice", "_ms_sub",
                      "_ms_kappa", "_eq_content", "_eq_B", "_eq_D", "_eq_A", "_eq_dm", "_eq_Am",
                      "_eq_W", "_reducible_unlabeled"}
            expected_functions = common | ({"_eq_R", "count_nonisomorphic_reducible_cfgs"} if rooted else
                {"_eq_S", "count_nonisomorphic_reducible_single_source", "count_nonisomorphic_reducible_strong"})
            assert set(references) == expected_functions
            assert references[node.name] == certificate["reference_function_body"]
            shared = certificate["shared_evaluator_proofs"]
            assert {"numeric_table_evaluate_correct", "numeric_fixed_header_evaluate_model",
                    "numeric_reachable_evaluate_model", "permutation_inventory_weight_of_profile_size"} <= set(shared)
            for theorem in shared + certificate["both_family_inverse_proofs"]:
                assert "ReducibleFlow.Formal." + theorem in audited, (aid, "Unaudited shared inverse/evaluator")
                if theorem not in refs:
                    refs.append(theorem)
            required += shared
            if aid == "A399036":
                required.append(certificate["canonical_source_isomorphism_proof"])
                assert certificate["canonical_source_isomorphism_proof"] == "oeis_source_plain_isomorphism_fixes_entry"
            if not rooted:
                assert certificate["strong"] is (aid == "A399037")
            verify_catalogue_query(core_path, proposal, certificate)
            assert "ReducibleFlow.Formal." + certificate["actual_core_native_query"] in audited
        elif aid in {"A398798", "A399674", "A399875", "A400122"}:
            schema = "unlabeled_endpoint_v1"
            pointed = aid in {"A398798", "A399674"}
            looped = aid in {"A399674", "A400122"}
            assert certificate["reference_function"] == node.name
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["loops"] is looped and certificate["single_sink"] is True
            assert certificate["no_cpython_execution_claim"] and certificate["no_open_vall_or_tower_dependency"]
            assert certificate["no_assumed_evaluator_or_callback_correctness"]
            assert certificate["separate_standalone_program_not_closed"]
            assert certificate["internal_zero_export"] == 1
            assert certificate["offset_value"] == (2 if aid == "A399674" else 1)
            required = [certificate[field] for field in (
                "whole_source_count_proof", "whole_orbit_count_proof", "literal_count_proof",
                "native_query_theorem", "complete_table_theorem", "table_getter_theorem",
                "reference_index_proof", "actual_core_query_proof", "literal_catalogue_name_proof", "offset_proof",
                "two_vertex_boundary_proof", "coincident_endpoint_count_proof", "both_endpoint_inventory_conversion")]
            gate = "G3" if pointed else "G2"
            required += [certificate[gate + suffix] for suffix in (
                "_full_model", "_table_model", "_supported_sum_model")]
            for field in (gate + "_native_evaluator", gate + "_native_table", "actual_core_native_query"):
                assert "ReducibleFlow.Formal." + certificate[field] in audited, (aid, field)
            prefix = "oeis_pointed_exit" if pointed else "oeis_loopy_source_sink" if looped else "oeis_source_sink"
            required += [prefix + "_orbit_numerator_exact", prefix + "_partition_sum_model"]
            semantics = certificate["reference_semantics"]
            if pointed:
                required += [certificate[field] for field in (
                    "R2_complete_fixed_model", "arbitrary_frame_actual_R2_count", "loop_partition_count_proof")]
                required += ["oeis_pointed_exit_orbit_remainder_zero", "oeis_pointed_exit_fixed_source_zero_guard"]
            else:
                required += [certificate[field] for field in (
                    "arbitrary_frame_actual_G2_count", "canonical_endpoint_isomorphism_proof")]
                required.append("a" + aid[1:] + "_burnside_remainder_zero")
                if looped:
                    required += [certificate["arbitrary_frame_actual_loop_count"], certificate["loop_partition_count_proof"]]
            assert semantics["kind"] == ("R2" if pointed else "S2")
            assert semantics["fixed_vertices"] == 2 and semantics["single_sink"] is True
            assert semantics["coincident_endpoint_size"] == 1
            assert semantics["non_endpoint_cycle_partition_mass"] == "n-2 for n>=2"
            assert semantics["loop_flag"] is looped and semantics["positive_index"] == "n-1"
            assert semantics["positive_table_sizes"] == "1..bound"
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            expected_sources = ({"NumericPointedCoReachCells", "NumericPointedCoReachNative",
                "NumericPointedCoReachNativeSum", "OeisPointedExitFixedNative", "OeisPointedExitOrbitFamilies",
                "OeisPointedExitOrbitBurnside", "OeisPointedExitOrbitExports"} if pointed else
                {"OeisLoopySourceSinkFamilies", "OeisLoopySourceSinkFixedNative", "OeisLoopySourceSinkBurnside",
                 "OeisLoopySourceSinkExports"} if looped else
                {"NumericCoReachSinkCells", "NumericCoReachSinkNative", "NumericCoReachSinkNativeSum",
                 "OeisSourceSinkFixedNative", "OeisSourceSinkOrbitFamilies", "OeisSourceSinkOrbitBurnside",
                 "OeisSourceSinkOrbitExports"})
            assert set(sources) == expected_sources
            for item in certificate.get("shared_source_modules", []):
                assert item["module"] not in sources
                sources[item["module"]] = item["source_sha256"]
            references = certificate["reference_functions"]
            common = {"_partitions", "_parts", "_permcount", "_ms_subs", "_ms_choice", "_ms_sub",
                "_ms_kappa", "_eq_content", "_eq_B", "_eq_D", "_eq_A", "_eq_dm", "_eq_Am", "_eq_W",
                "_reducible_unlabeled"}
            expected_functions = common | ({"_eq_G3", "_eq_R2", "count_nonisomorphic_reducible_cfgs"}
                if pointed else {"_eq_G2", "_eq_S2", "count_nonisomorphic_reducible_single_source"})
            assert set(references) == expected_functions
            assert references[node.name] == certificate["reference_function_body"]
            shared = certificate["shared_evaluator_proofs"]
            assert {"numeric_reachable_evaluate_model", "permutation_inventory_weight_of_profile_size"} <= set(shared)
            for theorem in shared + certificate["both_family_inverse_proofs"]:
                assert "ReducibleFlow.Formal." + theorem in audited, (aid, "Unaudited endpoint dependency")
                if theorem not in refs:
                    refs.append(theorem)
            required += shared
            verify_catalogue_query(core_path, proposal, certificate)
        else:
            # Published CFG certificates use integer cache tables rather than
            # rational-series extraction. Check their full table/index/capacity
            # clauses AND all three reviewed cache/evaluator function hashes.
            exit_entry = aid in {"A397655", "A397967"}
            election_entry = aid == "A397965"
            schema = "labeled_source_election_v1" if election_entry else "labeled_cfg_exit_v1" if exit_entry else "labeled_cfg_cache_v1"
            assert aid in {"A398465", "A394955", "A397470", "A397655", "A397967", "A397965"}, (aid, "Unreviewed cache schema")
            assert certificate["reference_function"] == node.name
            assert certificate["published_offset"] == proposal["offset"] == 1
            assert certificate["loops"] is False
            if not election_entry:
                assert certificate["single_sink"] is exit_entry
            assert certificate["no_cpython_execution_claim"]
            assert certificate["no_open_vall_or_tower_dependency"]
            required = [certificate[field] for field in (
                "whole_source_count_proof", "native_query_theorem", "complete_table_theorem",
                "table_getter_theorem", "reference_index_proof", "reference_capacity_proof",
                "actual_capacity_bound", "offset_proof")]
            required.append(certificate["internal_zero_export"]["proof"])
            sources = {item["module"]: item["source_sha256"] for item in certificate["source_modules"]}
            assert len(sources) == len(certificate["source_modules"])
            references = {
                node.name: certificate["reference_function_body"],
                "_reducible_labeled_system": certificate["reference_cache_wrapper"],
                "_reducible_labeled_system_cached": certificate["reference_cache_body"],
            }
            if election_entry:
                required += [certificate[field] for field in (
                    "whole_assembly_count_proof", "literal_count_proof", "bounded_query_theorem",
                    "actual_core_query_proof", "actual_core_row_proof", "literal_catalogue_name_proof")]
                required += certificate["intermediate_header_inverse_proofs"]
                required += [certificate["internal_zero_export"]["literal_empty_count_proof"],
                             "oeis_election_all_headers_unique", "oeis_election_assembly_scc_iff",
                             "oeis_source_election_original_d_sum", "a397965_cached_positive_sum"]
                assert len(certificate["intermediate_header_inverse_proofs"]) == 2
                assert certificate["no_assumed_evaluator_or_callback_correctness"]
                assert certificate["separate_standalone_program_not_closed"]
                assert certificate["internal_zero_export"]["value"] == 1
                semantics = certificate["reference_semantics"]
                assert semantics["mode"] == "elections" and semantics["public_requested_selector"] == 3
                assert semantics["cache_return_order"] == ["R", "S", "W", "T", "R2", "S2"]
                assert semantics["positive_index"] == "n-1" and semantics["loop_default"] is False
                assert semantics["empty_export"] == 1
                assert set(sources) == {"OeisSourceElectionFamilies", "OeisSourceElectionAssemblyExtraction",
                    "OeisSourceElectionAssemblyRelations", "OeisSourceElectionAssemblyRecovery",
                    "OeisSourceElectionAssemblyBijection", "OeisSourceElectionCountExports"}
                verify_catalogue_query(core_path, proposal, certificate)
                for field in ("bounded_native_query", "reference_capacity_query", "actual_core_native_query"):
                    assert "ReducibleFlow.Formal." + certificate[field] in audited
            if exit_entry:
                required += [certificate[field] for field in (
                    "full_label_count_proof", "literal_count_proof", "actual_core_query_proof",
                    "literal_catalogue_name_proof")]
                required += ["oeis_fin_last_option_entry", "oeis_fin_last_option_exit",
                             "oeis_labeled_exit_g2_count", "oeis_labeled_exit_g3_count",
                             "oeis_labeled_exit_r2_written_sum", "oeis_labeled_exit_s2_written_sum",
                             "oeis_labeled_core_r2_row", "oeis_labeled_core_s2_row"]
                assert certificate["no_assumed_evaluator_or_callback_correctness"]
                assert certificate["separate_standalone_program_not_closed"]
                assert certificate["internal_zero_export"]["value"] == 1
                semantics = certificate["reference_semantics"]
                assert semantics["cache_return_order"] == ["R", "S", "W", "T", "R2", "S2"]
                assert semantics["public_requested_selector"] == (4 if aid == "A397655" else 5)
                assert semantics["positive_index"] == "n-1" and semantics["single_sink_parameter"]
                assert semantics["loop_default"] is False and semantics["empty_export"] == 1
                assert set(sources) == {"OeisLabeledExitFamilies", "OeisLabeledExitEvaluation",
                                        "OeisLabeledExitExports", "OeisLabeledExitSourceQueries"}
                # This export batch lists its new theorems; the unchanged
                # capacity lemma comes from the earlier audited CFG module.
                capacity = certificate["actual_capacity_bound"]
                assert capacity == "oeis_labeled_reference_capacity_bound"
                assert "ReducibleFlow.Formal." + capacity in audited
                if capacity not in refs:
                    refs.append(capacity)
                shared_module = "OeisLabeledCfgExports"
                sources[shared_module] = report["source_sha256"][shared_module]
                for field in ("reference_capacity_query", "actual_core_native_query"):
                    assert "ReducibleFlow.Formal." + certificate[field] in audited
                verify_catalogue_query(core_path, proposal, certificate)
        for shared in certificate.get("shared_reference_declarations", []):
            theorem, module = shared["declaration"], shared["module"]
            assert "ReducibleFlow.Formal." + theorem in audited, (aid, "Unaudited shared dependency")
            assert shared["source_sha256"] == report["source_sha256"][module]
            assert shared["audited_once"]
            sources[module] = shared["source_sha256"]
            if theorem not in refs:
                refs.append(theorem)
        if schema not in {"unrestricted_root_orbit_v1", "unrestricted_endpoint_orbit_v1", "unrestricted_degree_endpoint_v1"}:
            required += certificate["both_family_inverse_proofs"]
            assert len(certificate["both_family_inverse_proofs"]) == (6 if schema == "general_rooted_v1" else 4 if schema in {
                "unlabeled_orbit_v1", "unlabeled_endpoint_v1"} else 2)
        assert all(theorem in refs for theorem in required), (aid, "Missing certificate clause")
        assert sources, (aid, "Empty proof source map")
        for module, digest in sources.items():
            assert report["source_sha256"][module] == digest == file_digest(formal / (module + ".lean"))
        for field in ("literal_family", "literal_number", "native_query", "native_table"):
            assert "ReducibleFlow.Formal." + certificate[field] in audited, (aid, field, "Unaudited definition")
        fingerprints = {name: verified_function_fingerprint(aid, definitions[name], reference)
                        for name, reference in references.items()}
        program_name = proposal.get("prog_file", "core.py")
        program_path = core_path.parent / program_name
        program_definitions = {item.name: item for item in ast.parse(program_path.read_text(encoding="utf-8")).body
                               if isinstance(item, ast.FunctionDef)}
        standalone_matches = all(name in program_definitions and any(
            hashlib.sha256(dump.encode()).hexdigest() == fingerprint["function_ast_sha256"]
            for dump in normalized_function_dumps(program_definitions[name]).values())
            for name, fingerprint in fingerprints.items())
        if schema == "flat_series_v1":
            assert standalone_matches, (aid, "Standalone reviewed evaluator changed")
        certified[aid] = {
            "status": "independently_verified_closed", "verified_checkpoint": marker["commit"],
            "report_sha256": marker["report_sha256"], "registry_sha256": expected,
            "literal_family": certificate["literal_family"], "native_query": certificate["native_query"],
            "reference_function": node.name, **fingerprints[node.name], "positive_theorems": refs,
            "reference_functions": fingerprints, "entry_certificate_schema": schema,
            "standalone_program_source_sha256": file_digest(program_path),
            "standalone_reviewed_functions_match": standalone_matches,
            "standalone_primary_port_certificate": standalone_primary if schema == "labeled_cfg_cache_v1" else None,
            "standalone_whole_cfg_port_certificate": standalone_whole if program_name == "labeled_reducible_cfgs.py" else None,
            "standalone_everywhere_port_certificate": standalone_everywhere
                if program_name == "everywhere_reducible.py" else None,
            "standalone_recurrence_equivalence_review": (
                "Exact count/core-native certificate and the whole six-output labeled_reducible_cfgs.py mathematical PROGRAM independently verified, including dictionary, selectors, offsets, wrapper and alias. No CPython interpreter certificate."
                if standalone_whole and program_name == "labeled_reducible_cfgs.py" else
                "Exact count/core-native certificate and the whole everywhere_reducible.py mathematical program port independently verified, including all five selectors. No CPython execution certificate."
                if standalone_everywhere and program_name == "everywhere_reducible.py" else
                "Exact count/core-native production certificate verified; the separate whole everywhere_reducible.py mathematical port remains open, even if this query's syntax matches. No CPython execution certificate."
                if schema == "vall_polynomial_v1" else
                "Exact literal exit/source-sink count and actual core-native row/getter/capacity exports independently verified. The distinct hand-written standalone CFG program still needs T/R2/S2 and its complete dictionary; no CPython execution certificate."
                if schema == "labeled_cfg_exit_v1" else
                "Exact source-election family, complete assembly bijection and actual core-native T row/query/table/capacity exports independently verified. The distinct standalone T/R2/S2 schedule and full dictionary remain open; no CPython execution certificate."
                if schema == "labeled_source_election_v1" else
                "Exact literal isomorphism-class count, complete Burnside/factorial-divisibility and reviewed core-native exports independently verified. The separate standalone unlabeled program remains open; no CPython execution certificate."
                if schema in {"unlabeled_orbit_v1", "unlabeled_endpoint_v1"} else
                "Exact unrestricted root-reachable graph count, complete reachable-set/free-edge decomposition and actual _itilda/core.py native exports independently verified. This entry uses core.py, not a separate family script; no CPython execution certificate."
                if schema == "general_rooted_v1" else
                "Exact unrestricted fixed-entry/fixed-exit count, full reachable-set and complementary lambda decomposition, signed _sssink recurrence and actual core.py exports independently verified. Both endpoint labels and singleton/empty boundaries retained; no CPython execution certificate."
                if schema == "general_entry_exit_v1" else
                "Entire unrestricted rooted-isomorphism count with all loops, exact Burnside/Fraction normalization, monotone-cache/native selector and empty/singleton/offset exports independently verified. Other branches and the standalone program remain separate; no CPython execution certificate."
                if schema == "unrestricted_root_orbit_v1" else
                "Entire unrestricted ordered-entry/exit isomorphism count, genuine Strong Euler input, lossless integral Fraction conversion, actual doubly-pointed/cache execution and empty/singleton/offset exports independently verified. Other branches and standalone programs remain separate; no CPython execution certificate."
                if schema == "unrestricted_endpoint_orbit_v1" else
                "Entire unpointed degree-zero source/sink graph quotient, actual shifted inverse/Euler/Cauchy producer, lossless integral Fraction output, chronological cache execution and empty/singleton/two-vertex/offset exports independently verified. Other branches and standalone programs remain separate; no CPython execution certificate."
                if schema == "unrestricted_degree_endpoint_v1" else
                "Reviewed evaluator syntax matches; CPython execution is not kernel-certified."
                if standalone_matches else
                "R/S/W all-order mathematical standalone-program port and exact selectors independently verified; the full six-output program and CPython execution are not certified."
                if standalone_primary else
                "Public CFG program has a distinct implementation of the recurrence. Its separate all-order program-port equivalence audit remains; this certificate covers the literal count and reviewed core/native evaluator."),
            "source_sha256_by_module": sources,
            "cpython_interpreter_certificate": False,
            "scope": "Literal assigned-entry family, label/offset conventions, all-order counting formula and exact mathematical native evaluator export."
        }
    return certified


def verified_counting_prerequisites(formal: Path, marker: dict, report: dict) -> dict:
    """Review the actual Robinson helper separately from assigned OEIS IDs."""
    registry_path = formal / "OEIS_EXTENSION_LEDGER.json"
    manifest = json.loads((formal / marker["evidence"] / "source_manifest.json").read_text(encoding="utf-8-sig"))
    assert file_digest(registry_path) == manifest["enum_paper/formal/OEIS_EXTENSION_LEDGER.json"]
    registry = json.loads(registry_path.read_text(encoding="utf-8"))
    rows = registry.get("other_authored_prerequisites", [])
    assert isinstance(rows, list)
    matches = [row for row in rows if row["id"] == "A003030" and row.get("lean_certificate")]
    if not matches:
        return {}
    assert len(matches) == 1
    certificate = matches[0]["lean_certificate"]
    assert matches[0]["status"] == "closed_native_prerequisite_certificate"
    audit_path = formal / marker["evidence"] / "AllPublicDeclarations.lean.txt"
    assert file_digest(audit_path) == report["audit_source_sha256"]
    audited = audited_declarations(formal, audit_path)
    refs = list(certificate["all_order_positive_theorems"])
    assert refs and len(refs) == len(set(refs))
    shared = certificate["shared_evaluator_proofs"]
    assert {"general_rooted_evaluate_model", "general_pooled_evaluate_model",
            "general_pooled_co_cfg_count", "header_distribution_total_mass"} <= set(shared)
    for theorem in shared:
        if theorem not in refs:
            refs.append(theorem)
    required = [certificate[field] for field in (
        "whole_source_count_proof", "whole_size_count_proof", "actual_scc_predicate_proof",
        "coincident_family_count_proof", "recurrence_proof", "fuel_correctness_proof",
        "full_signed_evaluator_model", "literal_count_proof", "native_query_theorem",
        "arbitrary_frame_count_proof", "complete_table_theorem", "table_getter_theorem",
        "reference_index_proof", "actual_core_query_proof", "original_header_distribution_total_proof",
        "offset_proof", "internal_zero_export", "literal_empty_count_proof",
        "literal_singleton_count_proof", "two_vertex_boundary_proof")]
    required += ["robinson_strong_entry_exit_roundtrip", "robinson_entry_exit_strong_roundtrip",
                 "robinson_strong_graph_count_by_size", "a003030_native_table_length"]
    assert all(theorem in refs for theorem in required)
    assert all("ReducibleFlow.Formal." + theorem in audited for theorem in refs)
    sources = {}
    for item in certificate["source_modules"] + certificate["shared_source_modules"]:
        module, digest = item["module"], item["source_sha256"]
        assert module not in sources
        assert digest == report["source_sha256"][module] == file_digest(formal / (module + ".lean"))
        sources[module] = digest
    assert {item["module"] for item in certificate["source_modules"]} == {
        "RobinsonStrongGraphCounts", "RobinsonStrongSccCounts", "RobinsonStrongNative", "OeisRobinsonStrongExports"}
    for definition in ("StrongSimpleGraph", "StrongSimpleNumber", "A003030Native",
                       "robinsonStrongEvaluate", "A003030CoreNativeQuery"):
        assert "ReducibleFlow.Formal." + definition in audited
    assert certificate["published_offset"] == certificate["offset_value"] == 1
    assert certificate["no_cpython_execution_claim"] and certificate["no_assumed_evaluator_or_callback_correctness"]
    assert certificate["no_actual_election_or_standalone_program_gate_closed"]
    assert certificate["reference_semantics"]["no_HU_reducibility_condition"] is True
    assert certificate["reference_semantics"]["loops"] is False
    assert set(certificate["reference_functions"]) == {"_strong_labeled", "_itilda", "_lam"}
    core_path = formal.parents[1] / "rfg_enum/core.py"
    definitions = {node.name: node for node in ast.parse(core_path.read_text(encoding="utf-8")).body
                   if isinstance(node, ast.FunctionDef)}
    fingerprints = {name: verified_function_fingerprint("A003030 prerequisite", definitions[name], reference)
                    for name, reference in certificate["reference_functions"].items()}
    return {"A003030": {"status": "independently_verified_closed", "verified_checkpoint": marker["commit"],
        "report_sha256": marker["report_sha256"], "positive_theorems": refs,
        "source_sha256_by_module": sources, "reference_functions": fingerprints,
        "cpython_interpreter_certificate": False,
        "scope": "Entire literal total-strong count, actual Robinson helper/native exports and original header-total identity. Does not close an assigned entry, whole election program or interpreter."}}
