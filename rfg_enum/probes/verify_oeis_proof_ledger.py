"""Offline proof/status ledger checks; no expensive counting or Lean jobs."""
from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import sys
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from rfg_enum import core  # noqa: E402
from rfg_enum.build_oeis_programs import _sync_sequence_metadata  # noqa: E402
from rfg_enum.oeis_entry_proofs import normalized_function_dumps, verified_counting_prerequisites, verified_entry_certificates, verified_unassigned_family_certificates  # noqa: E402
import copy
import hashlib

data_path = REPO / "rfg_enum/sequence_data.json"
before = json.loads(data_path.read_text())
_sync_sequence_metadata()  # Mechanical metadata regeneration only.
after = json.loads(data_path.read_text())
assert set(before["families"]) == set(after["families"])
for key, old in before["families"].items():
    new = after["families"][key]
    for field in old.keys() | new.keys():
        if key in {"labeled_flat_strong", "labeled_reducible_selfcores", "unlabeled_reducible_digraphs_some"} and field in {"oeis_id", "joeis_status"}:
            aid = {'labeled_flat_strong': 'A398335', 'labeled_reducible_selfcores': 'A399853',
                   'unlabeled_reducible_digraphs_some': 'A399885'}[key]
            assert new.get(field) == {"oeis_id": aid, "joeis_status": "implemented"}[field]
            continue
        if field not in {"oeis_status", "oeis_draft_status", "oeis_draft_reviewer", "oeis_pending_edit"}:
            assert old.get(field) == new.get(field), (key, field)

ledger = json.loads((REPO / "rfg_enum/oeis_proof_ledger.json").read_text())
assert len(ledger["families"]) == len(core.OEIS_PROPOSALS) == 37
assert ledger["summary"]["public_authored_sequences"] == 37
assert ledger["summary"]["assigned_sequences_including_private_drafts"] == 37
assert ledger["summary"]["active_draft_edits"] == 0
assert ledger["summary"]["public_counting_results_lean_verified"] == 37
assert ledger["summary"]["assigned_counting_results_lean_verified"] == 37
certified_ids = {"A400124", "A400560", "A398465", "A394955", "A397470", "A400123", "A400559",
                 "A397655", "A397967", "A397965", "A397968", "A398796", "A399036", "A399037",
                 "A398798", "A399674", "A399875", "A400122", "A396110", "A396136", "A396854",
                 "A398207", "A398256", "A398257", "A398335", "A401321", "A398815", "A399554", "A401522", "A399853", "A399885",
                 "A401993", "A401994", "A401995", "A402354", "A402355", "A402357"}
assert ledger["summary"]["assigned_exact_entry_certificates_verified"] == len(certified_ids)
assert ledger["summary"]["public_exact_entry_certificates_verified"] == 37
assert ledger["joeis"]["implemented_entries"] == 37
valid_header_keys = {"labeled_strong_some_valid_header", "labeled_strong_two_valid_headers",
    "labeled_strong_no_valid_header", "labeled_reducible_digraphs_some", "labeled_reducible_digraphs_every",
    "labeled_reducible_selfcores"}
unlabeled_election_keys = {"unlabeled_reducible_digraphs_some", "unlabeled_reducible_digraphs_every",
    "unlabeled_reducible_digraphs_some_loops", "unlabeled_reducible_digraphs_every_loops",
    "unlabeled_strong_all_valid", "unlabeled_strong_uee"}
assert ledger["summary"]["unassigned_exact_family_certificates_verified"] == 0
assert ledger["summary"]["all_catalogue_exact_family_certificates_verified"] == 37
assert ledger["summary"]["valid_header_exact_family_interfaces_verified"] == 6
assert ledger["summary"]["standalone_valid_header_whole_mathematical_program_verified"] is True
assert not ledger["valid_header_family_progress"]["submission_family_held_until_complete"]
assert ledger["summary"]["supplemental_assigned_family_certificates_verified"] == 13
assert ledger["summary"]["standalone_labeled_cfg_whole_mathematical_program_verified"] is True
whole_cfg_port = ledger["standalone_labeled_cfg_whole_mathematical_program"]
assert whole_cfg_port["verified_checkpoint"] == ledger["verified_checkpoint"]
assert whole_cfg_port["whole_six_output_program_verified"] and whole_cfg_port["remaining_outputs"] == []
assert len(whole_cfg_port["literal_selectors"]) == 6 and not whole_cfg_port["cpython_interpreter_certificate"]
assert ledger["summary"]["public_counting_foundations_only"] == 0
assert ledger["summary"]["public_counting_proofs_pending"] == 0
assert ledger["summary"]["public_standalone_cfg_primary_ports_verified"] == 3
assert ledger["summary"]["standalone_everywhere_mathematical_program_verified"] is True
everywhere_port = ledger["standalone_everywhere_mathematical_program"]
assert everywhere_port["status"] == "independently_verified_whole_mathematical_port"
assert everywhere_port["verified_checkpoint"] == ledger["verified_checkpoint"]
assert everywhere_port["top_level_functions_verified"] == 10
assert everywhere_port["nested_functions_bound"] == 7
assert everywhere_port["whole_mathematical_program_verified"]
assert not everywhere_port["cpython_interpreter_certificate"]
assert len(everywhere_port["literal_selectors"]) == 5
assert sum(ledger["summary"][field] for field in (
    "public_exact_entry_certificates_verified", "public_counting_foundations_only",
    "public_counting_proofs_pending")) == 37
assert not ledger["A400124"]["edit_ready_to_propose"]
assert ledger["A400124"]["correction_already_published"]
assert not ledger["A400124"]["requires_open_vall_or_tower_rows"]
for proposal in core.OEIS_PROPOSALS:
    row = ledger["families"][proposal["key"]]
    assert row["oeis_id"] == proposal.get("oeis_id")
    assert row["oeis_status"] == proposal.get("oeis_status", "unsubmitted")
    assert row["local_offset"] == proposal["offset"]
    status = core.oeis_formal_status(proposal["key"])
    if row["fully_lean_verified_native_entry"]:
        assert proposal.get("oeis_id") in certified_ids or proposal["key"] in valid_header_keys | unlabeled_election_keys | {"labeled_flat_strong"}
        assert row["entry_certificate"]["verified_checkpoint"] == ledger["verified_checkpoint"]
        assert status.startswith("exact entry/counting/native evaluator certificate independently Lean verified")
    elif row["mathematical_result_fully_lean_verified"]:
        assert status.startswith("counting theorem and Lean evaluator verified")
        assert not row["outstanding_rows"]
        assert all(ledger["extension_obligations"][key]["status"] == "independently_verified_closed"
                   for key in row["extension_dependencies"])
    else:
        assert status.startswith("pending: ")
    assert not row["python_program_kernel_certified"]
assert core.oeis_catalogue_issues() == []

by_id = {p.get("oeis_id"): p for p in core.OEIS_PROPOSALS if p.get("oeis_id")}
assert by_id["A400123"]["oeis_status"] == "approved"
assert by_id["A400560"]["oeis_status"] == "approved"
assert by_id["A400560"]["oeis_draft_status"] == "approved"
assert by_id["A400559"]["oeis_status"] == "approved"
assert by_id["A401321"]["oeis_status"] == "approved"
assert by_id["A401321"]["oeis_draft_status"] == "approved"
assert by_id["A400124"]["oeis_status"] == "approved"
assert by_id["A400124"]["oeis_draft_status"] == "approved"
assert by_id["A400124"].get('oeis_published_offset') is None
assert not ledger["A400124"]["pending_edit_not_yet_proposed"]
flat_strong_row = ledger["families"]["labeled_flat_strong"]
assert flat_strong_row["fully_lean_verified_native_entry"] and flat_strong_row["local_offset"] == 1
assert flat_strong_row["oeis_id"] == "A398335" and flat_strong_row["oeis_status"] == "approved"
assert flat_strong_row["draft_status"] == "approved"
assert flat_strong_row["public_authorship_confirmed"]
assert {row['id'] for row in ledger["authorship_audit"]["publication_updates"][-3:]} == {"A402354", "A402355", "A402357"}
submission_order = ledger["submission_policy"]["valid_header_submission_order"]
assert submission_order["main_entry_key"] == "labeled_strong_some_valid_header"
assert submission_order["main_entry_id"] == "A401321"
assert submission_order["main_entry_published"]
assert submission_order["remaining_submission_batches"] == []
assert submission_order["proposed_entries"] == {}
assert submission_order['editing_entries'] == {}
assert submission_order['proposed_unlabeled_entries'] == {}
assert submission_order['published_unlabeled_entries'] == {
    'unlabeled_reducible_digraphs_some': 'A399885',
    'unlabeled_reducible_digraphs_every': 'A401994',
    'unlabeled_reducible_digraphs_some_loops': 'A401995',
    'unlabeled_reducible_digraphs_every_loops': 'A402354',
    'unlabeled_strong_all_valid': 'A402355',
    'unlabeled_strong_uee': 'A402357'}
assert by_id['A399885']['oeis_status'] == by_id['A399885']['oeis_draft_status'] == 'approved'
assert submission_order["published_linked_entries"] == {
    "labeled_strong_no_valid_header": "A398815",
    "labeled_reducible_digraphs_some": "A399554",
    "labeled_reducible_digraphs_every": "A401522",
    "labeled_reducible_selfcores": "A399853",
    "labeled_strong_two_valid_headers": "A401993"}
assert all(by_id[aid]['oeis_status'] == by_id[aid]['oeis_draft_status'] == 'approved'
           for aid in (*submission_order['published_linked_entries'].values(),
                       *submission_order['published_unlabeled_entries'].values()))
assert all(by_id[aid]['oeis_status'] == by_id[aid]['oeis_draft_status'] == 'proposed'
           for aid in list(submission_order['proposed_entries'].values())
                      + list(submission_order['proposed_unlabeled_entries'].values()))
assert submission_order["linked_entries_follow_main"]
assert submission_order["all_six_exact_interfaces_and_mathematical_program_verified"]
assert submission_order["no_new_a_number_assumed"]
assert ledger['submission_policy']['final_submission_batches'] == [list(batch) for batch in core._FINAL_SUBMISSION_BATCHES]
assert not any(proposal.get('oeis_status') != 'approved' for proposal in core.OEIS_PROPOSALS)
assert all(p['joeis_status'] == 'implemented' and p['joeis_url'] == core.joeis_source_url(p['oeis_id'])
           for p in core.OEIS_PROPOSALS)
assert set(by_id) == certified_ids
assert flat_strong_row["entry_certificate"]["public_selector_theorem"] == "standalone_everywhere_selector_flat_strong"
assert flat_strong_row["entry_certificate"]["literal_number"] == "FlatStrongNumber"
optional = ledger["optional_other_authored_corollaries"]
assert optional["priority"] == "COMPLETED_PROOFS_LOCAL_RELEASE_HANDOFF"
assert optional["candidate_count"] == 17 and optional["status"] == "all_17_independently_verified_exact_graph_native_interfaces"
assert len(optional["verified_certificates"]) == 17
assert optional["no_optional_proof_jobs_authorized_before_gate"]
text_ledger = (REPO / "rfg_enum/OEIS_SUBMISSION_LEDGER.txt").read_text()
assert "A398335 | published | LEAN EXACT ENTRY/EVALUATOR VERIFIED | labeled_flat_strong" in text_ledger
assert "ADDITIONAL OTHER-AUTHORED OEIS GRAPH INTERFACES -- ALL 17 VERIFIED" in text_ledger
assert "A400560 | published | LEAN EXACT ENTRY/EVALUATOR VERIFIED" in text_ledger
assert "Standalone valid-header mathematical PROGRAM: INDEPENDENTLY VERIFIED" in text_ledger
assert ledger["summary"]["whole_mathematical_programs_verified"] == 5

# Cross-version empty-field normalization must preserve the entire evaluator,
# not just a function name, signature, or successful finite prefix.
definitions = {node.name: node for node in ast.parse((REPO / "rfg_enum/core.py").read_text()).body
               if isinstance(node, ast.FunctionDef)}
standalone_cache = {}
for aid in sorted(certified_ids):
    cert = ledger["families"][by_id[aid]["key"]]["entry_certificate"]
    program = by_id[aid].get("prog_file", "core.py")
    if cert['entry_certificate_schema'] == 'unlabeled_election_family_v1':
        assert aid in {'A399885', 'A401994', 'A401995', 'A402354', 'A402355', 'A402357'} and cert['oeis_id'] == aid
        assert cert['assignment_review']['offset'] == 1
        assert cert['catalogue_helpers_ast_equal'] == 62 and cert['catalogue_cold_globals_equal'] == 16
        assert cert['program_source_sha256'] == hashlib.sha256((REPO / 'rfg_enum' / program).read_bytes()).hexdigest()
        assert cert['source_program_certificate_sha256'] == ledger['standalone_unlabeled_election_whole_mathematical_program']['certificate_sha256']
        continue
    if program not in standalone_cache:
        standalone_cache[program] = {node.name: node for node in
                                    ast.parse((REPO / "rfg_enum" / program).read_text()).body
                                    if isinstance(node, ast.FunctionDef)}
    for name, fingerprint in cert["reference_functions"].items():
        node = definitions[name]
        digest = fingerprint["function_ast_sha256"]
        assert digest in {hashlib.sha256(dump.encode()).hexdigest()
                          for dump in normalized_function_dumps(node).values()}
        if cert["entry_certificate_schema"] == "valid_header_family_v1":
            # The core callbacks and public mass-recursion implementation have
            # separately reviewed ASTs and an all-order proved adapter. They
            # need not expose identical helper names in the public module.
            assert program == "valid_header_elections.py"
            assert cert["whole_valid_header_program_verified"]
            assert cert["public_reference_functions"]
            for public_name, public_fingerprint in cert["public_reference_functions"].items():
                public_digest = public_fingerprint["function_ast_sha256"]
                assert public_digest in {hashlib.sha256(dump.encode()).hexdigest() for dump in
                    normalized_function_dumps(standalone_cache[program][public_name]).values()}, (aid, public_name)
        elif cert["standalone_reviewed_functions_match"]:
            assert digest in {hashlib.sha256(dump.encode()).hexdigest() for dump in
                              normalized_function_dumps(standalone_cache[program][name]).values()}, (
                                  aid, name, "Standalone evaluator differs from reviewed reference")
        else:
            assert cert["entry_certificate_schema"] in {"labeled_cfg_cache_v1", "labeled_cfg_exit_v1",
                "labeled_source_election_v1", "unlabeled_orbit_v1", "unlabeled_endpoint_v1",
                "general_rooted_v1", "general_entry_exit_v1", "unrestricted_root_orbit_v1",
                "unrestricted_endpoint_orbit_v1", "unrestricted_degree_endpoint_v1", "vall_polynomial_v1"}
        changed_node = copy.deepcopy(node)
        changed_node.body.append(ast.Return(value=ast.Constant(value=999)))
        assert digest not in {hashlib.sha256(dump.encode()).hexdigest()
                              for dump in normalized_function_dumps(changed_node).values()}

general_cert = ledger["families"][by_id["A396110"]["key"]]["entry_certificate"]
assert general_cert["entry_certificate_schema"] == "general_rooted_v1"
assert set(general_cert["reference_functions"]) == {"_itilda", "count_labeled_cfgs"}
assert {"general_root_reachable_whole_subset_sum", "general_root_reachable_whole_size_sum",
        "general_root_free_bits_count", "general_rooted_evaluate_model",
        "a396110_native_arbitrary_frame", "a396110_core_native_export"} <= set(general_cert["positive_theorems"])
assert general_cert["standalone_primary_port_certificate"] is None
assert not general_cert["cpython_interpreter_certificate"]
assert ledger["families"][by_id["A396110"]["key"]]["script"] == "core.py"
assert ledger["extension_obligations"]["baseline:root-reach"]["status"] == "independently_verified_closed"
entry_exit_cert = ledger["families"][by_id["A396136"]["key"]]["entry_certificate"]
assert entry_exit_cert["entry_certificate_schema"] == "general_entry_exit_v1"
assert set(entry_exit_cert["reference_functions"]) == {"_itilda", "_lam", "_sssink", "count_labeled_cfgs"}
assert {"general_entry_exit_whole_subset_sum", "general_entry_exit_whole_size_sum",
        "general_pooled_evaluate_model", "general_pooled_co_cfg_count",
        "general_entry_exit_evaluate_model", "a396136_two_vertex_boundary"} <= set(entry_exit_cert["positive_theorems"])
assert not entry_exit_cert["cpython_interpreter_certificate"]
rooted_unrestricted_cert = ledger["families"][by_id["A396854"]["key"]]["entry_certificate"]
assert rooted_unrestricted_cert["entry_certificate_schema"] == "unrestricted_root_orbit_v1"
assert {"entry_reach_whole_burnside_divisibility", "entry_reach_unlabeled_ogf_every_member_integral",
        "pointed_initially_actual_cache_execution_models", "a396854_actual_core_native_export",
        "a396854_literal_singleton_count", "a396854_internal_empty_row"} <= set(rooted_unrestricted_cert["positive_theorems"])
assert rooted_unrestricted_cert["standalone_primary_port_certificate"] is None
assert not rooted_unrestricted_cert["cpython_interpreter_certificate"]
assert ledger["extension_obligations"]["baseline:rooted-burnside"]["status"] == "independently_verified_closed"
for aid in ("A398207", "A398256"):
    paired_cert = ledger["families"][by_id[aid]["key"]]["entry_certificate"]
    assert paired_cert["entry_certificate_schema"] == "unrestricted_endpoint_orbit_v1"
    assert {"paired_endpoint_whole_burnside_divisibility", "paired_endpoint_whole_isomorphism_orbit_count",
            "positive_strong_set_whole_Euler_count_identity", "python_strong_integer_input_Euler_whole_models",
            "python_strong_ordinary_to_ints_lossless", "python_doubly_pointed_fraction_every_member_integral",
            "doubly_pointed_actual_cache_execution_models", "oeis_paired_endpoint_whole_literal_distinct_count",
            aid.lower() + "_literal_singleton_count", aid.lower() + "_core_empty_query"} <= set(
                paired_cert["positive_theorems"])
    assert paired_cert["standalone_primary_port_certificate"] is None
    assert not paired_cert["cpython_interpreter_certificate"]
    assert ledger["families"][by_id[aid]["key"]]["script"] == "core.py"
assert ledger["extension_obligations"]["baseline:entry-exit-burnside"]["status"] == "independently_verified_closed"
degree_endpoint_cert = ledger["families"][by_id["A398257"]["key"]]["entry_certificate"]
assert degree_endpoint_cert["entry_certificate_schema"] == "unrestricted_degree_endpoint_v1"
assert {"degree_source_sink_whole_burnside_divisibility",
        "degree_source_sink_action_orbit_plain_relation",
        "python_degree_endpoint_actual_shift_all_keys",
        "python_degree_endpoint_fraction_every_member_integral",
        "degree_source_sink_actual_chronological_cache_models",
        "oeis_degree_source_sink_literal_endpoint_loops_absent",
        "a398257_literal_singleton_count", "a398257_literal_two_count"} <= set(
            degree_endpoint_cert["positive_theorems"])
assert degree_endpoint_cert["standalone_primary_port_certificate"] is None
assert not degree_endpoint_cert["cpython_interpreter_certificate"]
assert ledger["extension_obligations"]["baseline:source-sink-burnside"]["status"] == "independently_verified_closed"
for key in ("baseline:lambda", "baseline:entry-exit", "helper:strong-robinson"):
    assert ledger["extension_obligations"][key]["status"] == "independently_verified_closed"
assert set(ledger["verified_other_authored_prerequisites"]) == {"A003030"}
robinson_cert = ledger["verified_other_authored_prerequisites"]["A003030"]
assert robinson_cert["verified_checkpoint"] == ledger["verified_checkpoint"]
assert {"robinson_root_scc_whole_size_sum", "robinson_strong_evaluate_model",
        "a003030_header_distribution_total_native"} <= set(robinson_cert["positive_theorems"])
assert not robinson_cert["cpython_interpreter_certificate"]

for aid in ("A400123", "A400559"):
    row = ledger["families"][by_id[aid]["key"]]
    assert row["mathematical_result_fully_lean_verified"] and not row["outstanding_rows"]
    cert = row["entry_certificate"]
    assert cert["entry_certificate_schema"] == "vall_polynomial_v1"
    assert "sese_polynomial_block_table_count" in cert["positive_theorems"]
    assert "sese_polynomial_vall_table_count" in cert["positive_theorems"]
    assert "sese_rational_coefficient_system_unique" in cert["positive_theorems"]
    assert "whole everywhere_reducible.py mathematical program port independently verified" in row["python_interface_review"]
    assert cert["standalone_everywhere_port_certificate"] == everywhere_port


for aid in ("A397655", "A397967"):
    cert = ledger["families"][by_id[aid]["key"]]["entry_certificate"]
    assert cert["entry_certificate_schema"] == "labeled_cfg_exit_v1"
    assert cert["standalone_primary_port_certificate"] is None
    assert cert["standalone_everywhere_port_certificate"] is None
    assert "oeis_labeled_exit_g2_count" in cert["positive_theorems"]
    assert "oeis_labeled_exit_g3_count" in cert["positive_theorems"]
    assert "a%s_core_native_export" % aid[1:] in cert["positive_theorems"]
    assert not cert["cpython_interpreter_certificate"]


election_cert = ledger["families"][by_id["A397965"]["key"]]["entry_certificate"]
assert election_cert["entry_certificate_schema"] == "labeled_source_election_v1"
assert "oeis_source_election_original_d_sum" in election_cert["positive_theorems"]
assert "a397965_core_native_t_row" in election_cert["positive_theorems"]
assert election_cert["standalone_primary_port_certificate"] is None
for aid in ("A397968", "A398796", "A399036", "A399037"):
    cert = ledger["families"][by_id[aid]["key"]]["entry_certificate"]
    assert cert["entry_certificate_schema"] == "unlabeled_orbit_v1"
    assert "numeric_table_evaluate_correct" in cert["positive_theorems"]
    prefix = "oeis_rooted" if aid in {"A397968", "A398796"} else "oeis_source_strong"
    assert prefix + "_orbit_numerator_exact" in cert["positive_theorems"]
    assert prefix + "_orbit_remainder_zero" in cert["positive_theorems"]
    assert not cert["cpython_interpreter_certificate"]
    assert cert["standalone_primary_port_certificate"] is None
source_cert = ledger["families"][by_id["A399036"]["key"]]["entry_certificate"]
assert "oeis_source_plain_isomorphism_fixes_entry" in source_cert["positive_theorems"]

for aid in ("A398798", "A399674", "A399875", "A400122"):
    cert = ledger["families"][by_id[aid]["key"]]["entry_certificate"]
    assert cert["entry_certificate_schema"] == "unlabeled_endpoint_v1"
    gate = "pointed_coreach" if aid in {"A398798", "A399674"} else "coreach_sink"
    assert "numeric_" + gate + "_evaluate_model" in cert["positive_theorems"]
    assert "numeric_" + gate + "_complete_native_table" in cert["positive_theorems"]
    assert "a" + aid[1:] + "_two_vertex_boundary" in cert["positive_theorems"]
    assert cert["standalone_primary_port_certificate"] is None
    assert not cert["cpython_interpreter_certificate"]

# The hand-written CFG public program is NOT syntax-identical to core.py.
# Test its executions, but do not promote finite agreement to a kernel proof.
from rfg_enum import labeled_reducible_cfgs as standalone_cfg
cfg_controls = standalone_cfg.sequence_terms(8)
for aid in ("A398465", "A394955", "A397470"):
    proposal = by_id[aid]
    expected = tuple(proposal["fn"](n) for n in range(1, 9))
    assert cfg_controls[proposal["key"]] == expected
    assert expected == tuple(after["families"][proposal["key"]]["terms"][:8])
    cert = ledger["families"][proposal["key"]]["entry_certificate"]
    assert not cert["standalone_reviewed_functions_match"]
    port = cert["standalone_primary_port_certificate"]
    assert port["status"] == "independently_verified_primary_projection"
    assert port["verified_checkpoint"] == ledger["verified_checkpoint"]
    assert port["verified_entry_ids"] == ["A398465", "A394955", "A397470"]
    assert port["remaining_outputs"] == ["T", "R2", "S2"]
    assert not port["whole_six_output_program_verified"] and not port["cpython_interpreter_certificate"]
    assert port["program_source_sha256"] == cert["standalone_program_source_sha256"]
    assert "standalone_cfg_actual_schedule_ordered" in port["positive_theorems"]
    assert "standalone_cfg_actual_dependencies" in port["positive_theorems"]
    assert "standalone_cfg_program_state_exact" in port["positive_theorems"]
    assert "standalone_cfg_strong_count_export" in port["positive_theorems"]

# A changed receipt must never leave a stale green status visible.
original_read = Path.read_text


formal = REPO / "rfg_enum/formal"
marker = json.loads((formal / "REMOTE_CHECKPOINT.json").read_text(encoding="utf-8-sig"))
report = json.loads((formal / marker["evidence"] / "report.json").read_text(encoding="utf-8-sig"))


def rejected_entry_review():
    try:
        verified_entry_certificates(formal, marker, report, core.OEIS_PROPOSALS)
    except AssertionError:
        return
    raise AssertionError("Damaged entry/index review must fail closed")


def missing_vall_index_clause(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A400559")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["reference_index_proof"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_vall_index_clause):
    rejected_entry_review()


def missing_exit_label_proof(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A397655")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["full_label_count_proof"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_exit_label_proof):
    rejected_entry_review()


def changed_exit_catalogue_flag(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/core.py":
        original = "fn=lambda n: count_labeled_reducible_cfgs(n, single_sink=True)"
        assert value.count(original) == 1
        return value.replace(original, "fn=lambda n: count_labeled_reducible_cfgs(n, single_sink=False)")
    return value


with patch.object(Path, "read_text", changed_exit_catalogue_flag):
    rejected_entry_review()


def missing_orbit_remainder_proof(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A398796")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove("oeis_rooted_orbit_remainder_zero")
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_orbit_remainder_proof):
    rejected_entry_review()


def changed_orbit_catalogue_loops(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/core.py":
        original = "fn=lambda n: count_nonisomorphic_reducible_cfgs(n, loops=True)"
        assert value.count(original) == 1
        return value.replace(original, "fn=lambda n: count_nonisomorphic_reducible_cfgs(n, loops=False)")
    return value


with patch.object(Path, "read_text", changed_orbit_catalogue_loops):
    rejected_entry_review()


def missing_election_assembly_proof(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A397965")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["whole_assembly_count_proof"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_election_assembly_proof):
    rejected_entry_review()


def missing_endpoint_native_model(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A398798")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["G3_full_model"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_endpoint_native_model):
    rejected_entry_review()


for missing_clause in ("genuine_Strong_integral_input_proof", "lossless_Strong_integer_input_proof",
                       "every_Fraction_integral_proof", "whole_actual_producer_native_models",
                       "cache_execution_theorem"):
    def missing_paired_endpoint_clause(path, *args, **kwargs):
        value = original_read(path, *args, **kwargs)
        if path.name == "OEIS_EXTENSION_LEDGER.json":
            registry = json.loads(value)
            certificate = next(row for row in registry["rows"] if row["id"] == "A398207")["lean_certificate"]
            certificate["all_order_positive_theorems"].remove(certificate[missing_clause])
            return json.dumps(registry)
        return value

    with patch.object(Path, "read_text", missing_paired_endpoint_clause):
        rejected_entry_review()


def damaged_paired_endpoint_roles(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A398256")["lean_certificate"]
        certificate["both_whole_graph_quotient_inverse_maps"] = "entryReachOrbitRootedLabels"
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", damaged_paired_endpoint_roles):
    rejected_entry_review()


def damaged_paired_endpoint_singleton(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A398256")["lean_certificate"]
        certificate["offset_value"] = 1
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", damaged_paired_endpoint_singleton):
    rejected_entry_review()


def changed_paired_endpoint_catalogue_loops(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/core.py":
        original = "fn=lambda n: count_nonisomorphic_cfgs(n, single_sink=True, loops=True)"
        assert value.count(original) == 1
        return value.replace(original, "fn=lambda n: count_nonisomorphic_cfgs(n, single_sink=True, loops=False)")
    return value


with patch.object(Path, "read_text", changed_paired_endpoint_catalogue_loops):
    rejected_entry_review()


for missing_clause in ("actual_shift_inverse_all_keys_proof", "every_Fraction_integral_proof",
                       "cache_chronological_execution_theorem", "endpoint_loops_forbidden_proof"):
    def missing_degree_endpoint_clause(path, *args, **kwargs):
        value = original_read(path, *args, **kwargs)
        if path.name == "OEIS_EXTENSION_LEDGER.json":
            registry = json.loads(value)
            certificate = next(row for row in registry["rows"] if row["id"] == "A398257")["lean_certificate"]
            certificate["all_order_positive_theorems"].remove(certificate[missing_clause])
            return json.dumps(registry)
        return value

    with patch.object(Path, "read_text", missing_degree_endpoint_clause):
        rejected_entry_review()


for damaged_field, damaged_value in (("offset_value", 2), ("two_vertex_value", 2),
                                     ("both_whole_graph_quotient_inverse_maps", "pairedEndpointOrbitRootedLabels")):
    def damaged_degree_endpoint_boundary_or_quotient(path, *args, **kwargs):
        value = original_read(path, *args, **kwargs)
        if path.name == "OEIS_EXTENSION_LEDGER.json":
            registry = json.loads(value)
            certificate = next(row for row in registry["rows"] if row["id"] == "A398257")["lean_certificate"]
            certificate[damaged_field] = damaged_value
            return json.dumps(registry)
        return value

    with patch.object(Path, "read_text", damaged_degree_endpoint_boundary_or_quotient):
        rejected_entry_review()


def changed_degree_endpoint_catalogue_loops(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/core.py":
        original = "fn=lambda n: count_nonisomorphic_single_source(n, single_sink=True, loops=True)"
        assert value.count(original) == 1
        return value.replace(original, "fn=lambda n: count_nonisomorphic_single_source(n, single_sink=True, loops=False)")
    return value


with patch.object(Path, "read_text", changed_degree_endpoint_catalogue_loops):
    rejected_entry_review()


def missing_general_rooted_count(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A396110")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["whole_size_count_proof"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_general_rooted_count):
    rejected_entry_review()


def missing_general_rooted_signed_model(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A396110")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["full_signed_evaluator_model"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_general_rooted_signed_model):
    rejected_entry_review()


def missing_entry_exit_complement_model(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A396136")["lean_certificate"]
        certificate["shared_evaluator_proofs"].remove("general_pooled_evaluate_model")
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_entry_exit_complement_model):
    rejected_entry_review()


def missing_unrestricted_root_fraction_integrality(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A396854")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["every_Fraction_integral_proof"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_unrestricted_root_fraction_integrality):
    rejected_entry_review()


def missing_unrestricted_root_cache_execution(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A396854")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["cache_execution_theorem"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_unrestricted_root_cache_execution):
    rejected_entry_review()


def missing_robinson_signed_model(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["other_authored_prerequisites"]
                           if row["id"] == "A003030")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove(certificate["full_signed_evaluator_model"])
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_robinson_signed_model):
    try:
        verified_counting_prerequisites(formal, marker, report)
    except AssertionError:
        pass
    else:
        raise AssertionError("Prerequisite review accepted a missing signed model")


def missing_loopy_endpoint_remainder(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        certificate = next(row for row in registry["rows"] if row["id"] == "A400122")["lean_certificate"]
        certificate["all_order_positive_theorems"].remove("a400122_burnside_remainder_zero")
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_loopy_endpoint_remainder):
    rejected_entry_review()


def missing_program_export(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        program = next(row for row in registry["standalone_program_obligations"]
                       if row["program"] == "rfg_enum/everywhere_reducible.py")
        program["dag_count_flatstrong_selector_progress"]["positive_theorems"].remove(
            "standalone_everywhere_program_source_export")
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_program_export):
    rejected_entry_review()


def missing_whole_cfg_dictionary_clause(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "OEIS_EXTENSION_LEDGER.json":
        registry = json.loads(value)
        registry["standalone_labeled_whole_program_progress"]["all_order_positive_theorems"].remove(
            "standalone_cfg_output_dictionary_whole_count")
        return json.dumps(registry)
    return value


with patch.object(Path, "read_text", missing_whole_cfg_dictionary_clause):
    rejected_entry_review()


for damaged_field, damaged_value in (("oeis_id", "A398336"), ("offset", 0), ("name", "Graphs with an elected root"),
                                     ("prog", ['(Python) everywhere_reducible_sequence("flat_everywhere_reducible", 20)'])):
    damaged_proposals = copy.deepcopy(core.OEIS_PROPOSALS)
    next(p for p in damaged_proposals if p["key"] == "labeled_flat_strong")[damaged_field] = damaged_value
    try:
        verified_unassigned_family_certificates(formal, marker, report, damaged_proposals, everywhere_port)
    except AssertionError:
        pass
    else:
        raise AssertionError("Wrong unassigned flat-strong literal interface was accepted")
damaged_port = copy.deepcopy(everywhere_port)
damaged_port["positive_theorems"].remove("standalone_everywhere_selector_flat_strong")
try:
    verified_unassigned_family_certificates(formal, marker, report, core.OEIS_PROPOSALS, damaged_port)
except AssertionError:
    pass
else:
    raise AssertionError("Missing flat-strong public selector proof was accepted")


def changed_flat_strong_catalogue_query(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/core.py":
        original = "fn=lambda n: count_labeled_flat_strong(n)"
        assert value.count(original) == 1
        return value.replace(original, "fn=lambda n: count_labeled_flat_strong(n + 1)")
    return value


with patch.object(Path, "read_text", changed_flat_strong_catalogue_query):
    try:
        verified_unassigned_family_certificates(formal, marker, report, core.OEIS_PROPOSALS, everywhere_port)
    except AssertionError:
        pass
    else:
        raise AssertionError("Changed unassigned flat-strong catalogue index was accepted")


def changed_program_body(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/everywhere_reducible.py":
        return value.replace("def everywhere_reducible_sequence(", "def changed_selector(", 1)
    return value


with patch.object(Path, "read_text", changed_program_body):
    rejected_entry_review()


def changed_vall_catalogue_index(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path == REPO / "rfg_enum/core.py":
        original = "fn=lambda n: sese_block_counts_closed(n)[n]"
        assert value.count(original) == 1
        return value.replace(original, "fn=lambda n: sese_block_counts_closed(n)[n - 1]")
    return value


with patch.object(Path, "read_text", changed_vall_catalogue_index):
    rejected_entry_review()


def mismatched_receipt(path, *args, **kwargs):
    value = original_read(path, *args, **kwargs)
    if path.name == "REMOTE_CHECKPOINT.json":
        marker = json.loads(value)
        marker["commit"] = "0" * 40
        return json.dumps(marker)
    return value


with patch.object(Path, "read_text", mismatched_receipt):
    assert "needs refresh" in core.oeis_formal_status("flat_plus_one_return")


def missing_ledger(path, *args, **kwargs):
    if path.name == "oeis_proof_ledger.json":
        raise FileNotFoundError(path)
    return original_read(path, *args, **kwargs)


with patch.object(Path, "read_text", missing_ledger):
    assert "not yet audited" in core.oeis_formal_status("flat_plus_one_return")

original_read_bytes = Path.read_bytes


def changed_program(path):
    if path.name in {"core.py", "everywhere_reducible.py", "labeled_reducible_cfgs.py", "unlabeled_reducible_cfgs.py"}:
        return b"changed program source"
    return original_read_bytes(path)


with patch.object(Path, "read_bytes", changed_program):
    for aid in certified_ids:
        assert "needs refresh" in core.oeis_formal_status(by_id[aid]["key"])

# Counter bodies are fingerprinted against the frozen review metadata above.
# No untracked .lake snapshot is a source or test dependency.
print("PASS 37-family proof ledger: all 37 published and implemented in jOEIS, no active drafts; A400124 correction published.")
print("PASS unchanged counting-function bodies and cached terms/offsets; only metadata auditor, lookup, formatter and b-file writer changed.")
print("PASS proof statuses fail safely when missing/stale; no Python-runtime certificate claimed.")
print("PASS all 37 published exact entry/core-native interfaces; no CPython interpreter certificate.")
print("PASS unrestricted loopy rooted count/cache review rejects missing Fraction-integrality or actual-cache execution proofs.")
print("PASS unrestricted paired-endpoint review rejects missing Strong-input/integrality/producer/cache proofs, lost endpoint roles, wrong singleton or changed loop flags.")
print("PASS unrestricted degree-endpoint review rejects missing shifted-inverse/integrality/chronological-cache/loop-absence proofs, wrong small counts, pointed quotients or changed loop flags.")
print("PASS complete A396136 endpoint/complement model and A003030 Robinson prerequisite; missing lambda/signed-model proofs rejected.")
print("PASS unrestricted root-reachable review rejects missing whole-size counting or signed-evaluator model proofs.")
print("PASS two-endpoint review rejects a missing full native model or loopy factorial-divisibility proof.")
print("PASS election/orbit review rejects missing whole-assembly/divisibility proofs and changed loop flags.")
print("PASS exit/source-sink certificate review rejects a missing last-label proof or changed catalogue flag.")
print("PASS whole-program review rejects a missing export theorem or changed selector body.")
print("PASS Vall certificate review rejects a missing index theorem or changed actual catalogue index.")
print("PASS complete independent labeled six-output mathematical PROGRAM, exact A398335 flat-strong selector, and explicit lowest-priority optional OEIS backlog; no CPython certificate.")
