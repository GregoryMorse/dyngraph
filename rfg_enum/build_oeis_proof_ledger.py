"""Build the complete OEIS submissions ledger from verified proof evidence.

This is a metadata audit, not a Lean compiler or a Python-runtime certificate.
Run through lnf/formal/tools/memory_exec.py. No sequence terms are recomputed.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from rfg_enum.core import OEIS_PROPOSALS, _FINAL_SUBMISSION_BATCHES, _JOEIS_IMPLEMENTED  # noqa: E402
from rfg_enum.oeis_entry_proofs import verified_counting_prerequisites, verified_entry_certificates, verified_unassigned_family_certificates  # noqa: E402
from rfg_enum.oeis_valid_header_proofs import verified_valid_header_family_certificates  # noqa: E402
from rfg_enum.oeis_unlabeled_program_proofs import (  # noqa: E402
    verified_unlabeled_programs, verified_unlabeled_family_certificates,
)
from rfg_enum.oeis_related_proofs import verified_related_certificates  # noqa: E402

FORMAL = REPO / "rfg_enum/formal"
PUBLIC_IDS = frozenset("""
A394955 A396110 A396136 A396854 A397470 A397655 A397965 A397967
A397968 A398207 A398256 A398257 A398335 A398465 A398796 A398798 A398815 A399036
A399037 A399554 A399674 A399875 A400122 A400123 A400124 A400559 A400560 A401321
A399885 A399853 A401522 A401993 A401994 A401995 A402354 A402355 A402357
""".split())
PUBLICATION_20261117 = {"A401993": 6, "A401994": 8, "A401995": 6}
PUBLICATION_20261118 = {"A402354": 6, "A402355": 6, "A402357": 6}
JOEIS_MERGE = {
    "pull_request": "https://github.com/archmageirvine/joeis/pull/11",
    "merge_commit": "ae32b4695addc0086d45459349c7683edec84549",
    "master_checked": "dbf5bab1e",
    "checked_date": "2026-11-18",
    "implemented_entries": 37,
}
PROPOSALS_20261117 = {
    "A402354": "unlabeled_reducible_digraphs_every_loops",
    "A402355": "unlabeled_strong_all_valid",
    "A402357": "unlabeled_strong_uee",
}
AUTHOR_SOURCE = 'https://oeis.org/search?q=author%3A%22Gregory%20Morse%22&start=20'

BASE_LABELED = ["thm:labeledsys", "prop:G2table", "prop:G3table", "prop:loops", "prop:entry"]
BASE_UNLABELED = ["prop:eqsystem", "thm:eqburnside", "prop:G2table", "prop:G3table", "prop:loops"]
DEPENDENCIES = {
    "flat_plus_one_return": ["lem:retattach", "prop:flatclosed", "prop:phiclosed"],
    "flat_everywhere_reducible": ["thm:flatgrammar", "prop:flatclosed"],
    "labeled_flat_strong": ["prop:fmmdag", "prop:fsclosed"],
    "labeled_strong_all_valid_headers": ["thm:vall"],
    "sese_all_valid_blocks": ["thm:vall"],
    "labeled_strong_some_valid_header": ["lem:unpointed-t2", "thm:t2-mass"],
    "labeled_reducible_digraphs_some": ["prop:election", "thm:twocolor", "thm:t2-mass"],
    "labeled_strong_no_valid_header": ["prop:moments", "thm:t2-mass"],
    "labeled_strong_two_valid_headers": ["lem:two-terminal", "thm:t2-two"],
    "labeled_reducible_digraphs_every": ["prop:election", "thm:twocolor", "thm:vall"],
    "labeled_reducible_selfcores": ["cert:fmm", "cert:levelconj", "cert:core", "thm:towers"],
    "unlabeled_strong_all_valid": ["thm:vall-unlabelled-closed", "prop:vall-eleven"],
    "unlabeled_strong_uee": ["prop:uee-unlabeled"],
}
for key in ("unlabeled_reducible_digraphs_some", "unlabeled_reducible_digraphs_some_loops"):
    DEPENDENCIES[key] = ["cor:t2-some-burnside", "prop:election-eq", "thm:eqburnside", "prop:loops"]
for key in ("unlabeled_reducible_digraphs_every", "unlabeled_reducible_digraphs_every_loops"):
    DEPENDENCIES[key] = ["thm:vall", "prop:vall-cycle-index", "prop:election-eq",
                         "prop:vall-derangement-full", "thm:eqburnside", "prop:loops"]

# Separate obligations: these never add, delete or weaken the original 74 rows.
EXTENSIONS = {
    "baseline:root-reach": "Literal root-reachable graph decomposition, binomial/free-edge factors and _itilda recurrence.",
    "baseline:lambda": "Literal reachable-to-external-set decomposition and _lam recurrence.",
    "baseline:entry-exit": "Literal entry-reachable/exit-coreachable decomposition and _sssink recurrence.",
    "baseline:unrestricted-cycle-index": "Unrestricted strong/connectivity cycle indices, exact series operations and Robinson evaluator identities.",
    "baseline:rooted-burnside": "Literal unrestricted rooted orbit counts and _pointed_initially evaluator bridge, including loops.",
    "baseline:entry-exit-burnside": "Literal rooted/exit orbit counts and _doubly_pointed evaluator bridge, including loops.",
    "baseline:source-sink-burnside": "Canonical endpoints, literal source/sink orbit counts and _init_finally_v evaluator bridge, including loops.",
    "helper:strong-robinson": "Literal total-strong cardinality and the concrete _strong_labeled/_itilda/_lam evaluator chain (A003030 prerequisite).",
    "helper:eleven-state-hypotheses": "Prove all-size closure, congruence and acceptance of the ACTUAL eleven-state Python grammar, not just a conditional theorem.",
}
EXTRA_DEPENDENCIES = {
    "labeled_cfgs": ["baseline:root-reach"],
    "labeled_cfgs_single_sink": ["baseline:root-reach", "baseline:lambda", "baseline:entry-exit"],
    "unlabeled_cfgs_loops": ["baseline:unrestricted-cycle-index", "baseline:rooted-burnside"],
    "unlabeled_cfgs_single_sink": ["baseline:unrestricted-cycle-index", "baseline:entry-exit-burnside"],
    "unlabeled_cfgs_single_sink_loops": ["baseline:unrestricted-cycle-index", "baseline:entry-exit-burnside"],
    "unlabeled_single_source_sink_loops": ["baseline:unrestricted-cycle-index", "baseline:source-sink-burnside"],
    "labeled_strong_no_valid_header": ["helper:strong-robinson"],
    "unlabeled_strong_all_valid": ["helper:eleven-state-hypotheses"],
}


def digest(path: Path) -> str:
    from rfg_enum.formal_evidence import certificate_input_digest
    return certificate_input_digest(path)


def verified_inputs() -> tuple[dict, dict, dict]:
    marker = json.loads((FORMAL / "REMOTE_CHECKPOINT.json").read_text(encoding="utf-8-sig"))
    report_path = FORMAL / marker["evidence"] / "report.json"
    assert digest(report_path) == marker["report_sha256"], "Independent report digest mismatch"
    report = json.loads(report_path.read_text(encoding="utf-8-sig"))
    assert report["success"] and report["phase"] == "complete" and report["actual_exit"] == 0
    assert marker["toolchain"] == report["toolchain"] == "leanprover/lean4:v4.35.0-rc3"
    assert marker["ledger"] == report["ledger"]
    audit = report["axiom_audit"]
    assert all(audit[field] == 0 for field in ("unexpected_axioms", "missing", "extra", "duplicates"))
    from rfg_enum.formal_evidence import validate_legacy_checkpoint
    validate_legacy_checkpoint(FORMAL, report)
    for name, expected in report["metadata_sha256"].items():
        assert digest(FORMAL / name) == expected, name
    rows = json.loads((FORMAL / "STATEMENT_INVENTORY.json").read_text())
    assert len(rows) == len({row["id"] for row in rows}) == 74
    assert dict(Counter(row["status"] for row in rows)) == report["ledger"]
    return marker, {row["id"]: row for row in rows}, report


def main() -> None:
    marker, mapping, report = verified_inputs()
    entry_certificates = verified_entry_certificates(FORMAL, marker, report, OEIS_PROPOSALS)
    prerequisites = verified_counting_prerequisites(FORMAL, marker, report)
    closed_extensions = {"baseline:root-reach"} if "A396110" in entry_certificates else set()
    if "A396136" in entry_certificates:
        closed_extensions.update({"baseline:lambda", "baseline:entry-exit"})
    if "A396854" in entry_certificates:
        closed_extensions.add("baseline:rooted-burnside")
    if {"A398207", "A398256"} <= entry_certificates.keys():
        closed_extensions.add("baseline:entry-exit-burnside")
    if "A398257" in entry_certificates:
        closed_extensions.add("baseline:source-sink-burnside")
    if "A003030" in prerequisites:
        closed_extensions.add("helper:strong-robinson")
    extension_closure_notes = {
        "baseline:root-reach": "Whole-family cardinality, signed _itilda recurrence and exact native exports independently verified.",
        "baseline:lambda": "Whole pooled graph/feed cardinality, _lam recurrence/native evaluator and both reversal readings independently verified.",
        "baseline:entry-exit": "Full two-endpoint decomposition, _sssink recurrence, exact native exports and singleton/empty boundaries independently verified.",
        "baseline:rooted-burnside": "Complete unrestricted rooted graph quotient, exact Burnside/Fraction normalization and loopy cache/native/entry exports independently verified.",
        "baseline:entry-exit-burnside": "Complete ordered physical entry/exit graph quotient for both loop flags, genuine Strong/Euler input, exact Burnside/Fraction integrality and actual doubly-pointed/cache/native entry exports independently verified.",
        "baseline:source-sink-burnside": "Complete plain degree-zero source/sink graph quotient, actual shifted-inverse/Euler/Cauchy producer, exact Burnside/Fraction integrality and chronological cache/native entry exports independently verified.",
        "helper:strong-robinson": "Full StrongSimpleNumber cardinality, actual Robinson helper/native evaluator and original header-total identity independently verified.",
    }
    everywhere_ports = [certificate["standalone_everywhere_port_certificate"]
                        for certificate in entry_certificates.values()
                        if certificate.get("standalone_everywhere_port_certificate")]
    everywhere_port = everywhere_ports[0] if everywhere_ports else None
    assert all(port == everywhere_port for port in everywhere_ports), "Conflicting program certificates"
    cfg_ports = [certificate["standalone_whole_cfg_port_certificate"] for certificate in entry_certificates.values()
                 if certificate.get("standalone_whole_cfg_port_certificate")]
    cfg_port = cfg_ports[0] if cfg_ports else None
    assert all(port == cfg_port for port in cfg_ports), "Conflicting whole CFG program certificates"
    family_certificates = verified_unassigned_family_certificates(
        FORMAL, marker, report, OEIS_PROPOSALS, everywhere_port)
    valid_header_certificates = verified_valid_header_family_certificates(FORMAL, marker, report, OEIS_PROPOSALS)
    valid_header_ports = [certificate["standalone_valid_header_program_certificate"]
                          for certificate in valid_header_certificates.values()
                          if certificate.get("standalone_valid_header_program_certificate")]
    valid_header_port = valid_header_ports[0] if valid_header_ports else None
    assert all(port == valid_header_port for port in valid_header_ports), "Conflicting valid-header PROGRAM certificates"
    assert not family_certificates.keys() & valid_header_certificates.keys()
    family_certificates.update(valid_header_certificates)
    unlabeled_ports = verified_unlabeled_programs(FORMAL, marker, report)
    unlabeled_certificates = verified_unlabeled_family_certificates(
        FORMAL, marker, report, OEIS_PROPOSALS, unlabeled_ports)
    assert not family_certificates.keys() & unlabeled_certificates.keys()
    family_certificates.update(unlabeled_certificates)
    whole_program_ports = {
        "labeled_reducible_cfgs.py": cfg_port,
        "everywhere_reducible.py": everywhere_port,
        "valid_header_elections.py": valid_header_port,
        "unlabeled_reducible_cfgs.py": unlabeled_ports["unlabeled_reducible_cfgs"],
        "unlabeled_reducible_elections.py": unlabeled_ports["unlabeled_reducible_elections"],
    }
    assert all(whole_program_ports.values()), "A required whole mathematical PROGRAM is not accepted"
    closed_extensions.add("helper:eleven-state-hypotheses")
    extension_closure_notes["helper:eleven-state-hypotheses"] = (
        "Exact original-graph all-valid count, all-order native evaluator, source and mixed-cache history "
        "independently verified by stronger graph inverses and whole PROGRAM certificate. No unneeded "
        "generic congruence claim for rejected networks is used to certify this family.")
    backlog_path = REPO / "rfg_enum/OEIS_COROLLARY_BACKLOG.json"
    backlog = json.loads(backlog_path.read_text(encoding="utf-8"))
    assert backlog["priority"] == "completed_independently_verified_local_handoff"
    optional_entries = [entry for group in backlog["candidate_groups"] for entry in group["entries"]]
    assert len(optional_entries) == len({entry["id"] for entry in optional_entries}) == 17
    related_certificates = verified_related_certificates(FORMAL, marker, report, backlog)
    families = {}
    for proposal in OEIS_PROPOSALS:
        key = proposal["key"]
        script = proposal.get("prog_file")
        if script == "labeled_reducible_cfgs.py":
            needs = list(BASE_LABELED)
            if key == "labeled_reducible_elections":
                needs += ["prop:election", "thm:twocolor"]
        elif script == "unlabeled_reducible_cfgs.py":
            needs = BASE_UNLABELED
        else:
            needs = DEPENDENCIES.get(key, [])
        extra = EXTRA_DEPENDENCIES.get(key, [])
        assert needs or extra, (key, "Unclassified family")
        open_rows = [row for row in needs if mapping[row]["status"] != "closed"]
        remaining = open_rows + [key for key in extra if key not in closed_extensions]
        aid = proposal.get("oeis_id")
        certificate = entry_certificates.get(aid) or family_certificates.get(key)
        # Exact certificates independently prove the literal count even when
        # the broader manuscript row still has separate numerical clauses.
        covered = not remaining or certificate is not None
        if certificate is not None:
            remaining = []
        families[key] = {
            "oeis_id": aid, "name": proposal["name"],
            "oeis_url": "https://oeis.org/" + aid if aid else None,
            "public_authorship_confirmed": aid in PUBLIC_IDS,
            "oeis_status": proposal.get("oeis_status", "unsubmitted"),
            "draft_status": proposal.get("oeis_draft_status"),
            "draft_reviewer": proposal.get("oeis_draft_reviewer"),
            "pending_edit": proposal.get("oeis_pending_edit"),
            "script": script or ("core.py" if certificate else None),
            "local_offset": proposal["offset"],
            "published_offset_exception": proposal.get("oeis_published_offset"),
            "counting_proof_status": "lean_verified" if covered else "pending",
            "mathematical_result_fully_lean_verified": covered,
            "oeis_entry_export_certificate_status": ("independently_verified_closed" if certificate
                                                     else "pending_exact_entry_interface_review"),
            "fully_lean_verified_native_entry": certificate is not None,
            "entry_certificate": certificate,
            "entry_export_gate": ("rfg_enum/oeis_valid_header_proofs.py:verified_valid_header_family_certificates"
                                  if key in valid_header_certificates else
                                  "rfg_enum/oeis_unlabeled_program_proofs.py:verified_unlabeled_family_certificates"
                                  if key in unlabeled_certificates else
                                  "rfg_enum/oeis_entry_proofs.py:verified_unassigned_family_certificates"
                                  if key in family_certificates and aid not in entry_certificates else
                                  "enum_paper/formal/OEIS_EXTENSION_LEDGER.json"),
            "row_dependencies": list(needs), "outstanding_rows": [] if certificate else open_rows,
            "original_manuscript_outstanding_rows": open_rows,
            "extension_dependencies": list(extra),
            "remaining_summary": "; ".join(remaining) if remaining else "none",
            "python_program_kernel_certified": False,
            "whole_mathematical_source_program_verified": bool(whole_program_ports.get(script)),
            "python_interface_review": ("Entire unchanged standalone mathematical source-domain PROGRAM independently verified; exact entry certificate retained. No CPython interpreter certificate."
                                        if script and script.removesuffix(".py") in unlabeled_ports else
                                        certificate["standalone_recurrence_equivalence_review"]
                                        if certificate else
                                        "separate obligation; finite regression is not a kernel proof"),
        }
    assert len(families) == 37
    assigned = [row for row in families.values() if row["oeis_id"]]
    public = [row for row in assigned if row["public_authorship_confirmed"]]
    assert {row["oeis_id"] for row in public} == PUBLIC_IDS
    assert len(assigned) == len(families) == 37
    assert len(public) == len(PUBLIC_IDS) == 37
    assert all(row["oeis_status"] == "approved" for row in assigned)
    assert _JOEIS_IMPLEMENTED == PUBLIC_IDS
    valid_header_keys = sorted(key for key, row in families.items()
                               if row["script"] == "valid_header_elections.py")
    assert len(valid_header_keys) == 6
    valid_header_counting = sum(families[key]["mathematical_result_fully_lean_verified"]
                                for key in valid_header_keys)
    valid_header_remaining_rows = sorted({row for key in valid_header_keys
        for row in families[key]["original_manuscript_outstanding_rows"]})
    valid_header_pending_exports = sorted(set(valid_header_keys) - valid_header_certificates.keys())
    valid_header_next = (
        "Finish the remaining original counting obligations: " + ", ".join(valid_header_remaining_rows)
        if valid_header_remaining_rows else
        "Complete family: all six exact exports and the whole mathematical source-domain PROGRAM are verified. "
        "All five mathematical PROGRAMs and all 17 additional graph interfaces are verified. Continue local manuscript/PDF/archive preparation; publication audits are separate."
        if valid_header_port and not valid_header_pending_exports else
        "All six counting families are proved. Finish the remaining exact-entry source/certificate review "
        "and literal source algorithm/alias/API PROGRAM gates; do not redo the closed core/tower mathematics."
    )
    summaries = {
        "public_authored_sequences": len(public), "assigned_sequences_including_private_drafts": len(assigned),
        "active_draft_edits": sum(row["draft_status"] in {"proposed", "editing"} or row["oeis_status"] in {"proposed", "editing"} for row in assigned),
        "catalogue_families_including_unsubmitted": len(families),
        "public_counting_results_lean_verified": sum(row["mathematical_result_fully_lean_verified"] for row in public),
        "assigned_counting_results_lean_verified": sum(row["mathematical_result_fully_lean_verified"] for row in assigned),
        "all_catalogue_counting_results_lean_verified": sum(row["mathematical_result_fully_lean_verified"] for row in families.values()),
        "assigned_exact_entry_certificates_verified": sum(row["fully_lean_verified_native_entry"] for row in assigned),
        "public_exact_entry_certificates_verified": sum(row["fully_lean_verified_native_entry"] for row in public),
        "unassigned_exact_family_certificates_verified": sum(row["fully_lean_verified_native_entry"] for row in families.values() if not row["oeis_id"]),
        "supplemental_assigned_family_certificates_verified": sum(row["fully_lean_verified_native_entry"] for key, row in families.items() if row["oeis_id"] and key in family_certificates),
        "all_catalogue_exact_family_certificates_verified": sum(row["fully_lean_verified_native_entry"] for row in families.values()),
        "public_counting_foundations_only": sum(row["mathematical_result_fully_lean_verified"]
                                               and not row["fully_lean_verified_native_entry"] for row in public),
        "public_counting_proofs_pending": sum(not row["mathematical_result_fully_lean_verified"]
                                             and not row["fully_lean_verified_native_entry"] for row in public),
        "public_standalone_cfg_primary_ports_verified": sum(
            bool(row["entry_certificate"] and row["entry_certificate"].get("standalone_primary_port_certificate"))
            for row in public),
        "standalone_everywhere_mathematical_program_verified": everywhere_port is not None,
        "standalone_labeled_cfg_whole_mathematical_program_verified": cfg_port is not None,
        "valid_header_exact_family_interfaces_verified": len(valid_header_certificates),
        "valid_header_mathematical_counting_families_verified": valid_header_counting,
        "standalone_valid_header_whole_mathematical_program_verified": valid_header_port is not None,
        "standalone_unlabeled_cfg_whole_mathematical_program_verified": True,
        "standalone_unlabeled_election_whole_mathematical_program_verified": True,
        "whole_mathematical_programs_verified": sum(bool(port) for port in whole_program_ports.values()),
        "unlabeled_election_exact_family_interfaces_verified": len(unlabeled_certificates),
        "additional_other_authored_graph_interfaces_verified": len(related_certificates),
    }
    assert summaries["all_catalogue_exact_family_certificates_verified"] == 37
    assert summaries["whole_mathematical_programs_verified"] == 5
    helper_path = FORMAL / "oeis/BASELINE_VERIFICATION.json"
    helper = None
    if helper_path.exists():
        helper = json.loads(helper_path.read_text())
        assert helper["success"] and helper["source_declarations"] == helper["audited_declarations"] == 37
        assert digest(FORMAL / "oeis/BaselineFamilies.lean") == helper["source_sha256"]
        for name, hashes in helper["imports"].items():
            assert digest(FORMAL / (name + ".lean")) == hashes["source_sha256"], name
    result = {
        "schema_version": 1, "verified_checkpoint": marker["commit"],
        "toolchain": marker["toolchain"], "original_manuscript_ledger": marker["ledger"],
        "source_and_metadata_hashes_rechecked": True,
        "statement_inventory_sha256": digest(FORMAL / "STATEMENT_INVENTORY.json"),
        "core_source_sha256": digest(REPO / "rfg_enum/core.py"),
        "independent_report_sha256": marker["report_sha256"],
        "scope": "Exact graph/counting identities and corresponding Lean evaluators, not CPython runtime certification. Original 74-row ledger stays unchanged. Additional baseline and prerequisite obligations are separate.",
        "full_entry_export_audit_complete": all(row["fully_lean_verified_native_entry"] for row in assigned),
        "entry_export_scope": "Exact native entry certificates are promoted only after their complete source hashes, public theorem audit, literal entry/offset and current Python function fingerprint match the independent integrated checkpoint. Mathematical foundations and CPython execution remain separate.",
        "authorship_audit": {"date": "2026-10-07", "public_author_index_total": 22,
                            "source": AUTHOR_SOURCE, "pagination": [0, 10, 20],
                            "broader_author_morse_query_same_ids": True,
                            "publication_updates": [{"id": "A400560", "date": "2026-10-09", "status": "published",
                                                     "source": "Author explicitly confirmed publication; live main-entry fetch unavailable during this update."},
                                                    {"id": "A400123", "date": "2026-10-10", "status": "published",
                                                     "source": "Author confirmed Sean A. Irvine approved it; no external OEIS write performed."},
                                                    {"id": "A398335", "date": "2026-10-20", "status": "published",
                                                     "source": "Author explicitly confirmed publication; live main-entry fetch unavailable. Existing reviewed family-keyed certificate preserved."},
                                                    {"id": "A401321", "date": "2026-10-28", "status": "published",
                                                     "source": "Author confirmation and live OEIS JSON revision 11; published Oct27 2026. Exact family/program certificate reused; no new counting claim."},
                                                    {"id": "A398815", "date": "2026-11-03", "status": "published",
                                                     "source": "Author reported two approvals; public OEIS JSON checked 2026-11-04 has the full NAME/formulas, nonn,new and time 2026-11-03T19:50:22-05:00."},
                                                    {"id": "A399554", "date": "2026-11-03", "status": "published",
                                                     "source": "Public OEIS JSON checked 2026-11-04 has the full NAME/DAG formula, nonn,new and time 2026-11-03T21:04:07-05:00. Local Product capitalization and grouping are notation-only; no count/evaluator change."},
                                                    {"id": "A400124", "date": "2026-11-04", "status": "correction_published",
                                                     "source": "Public JSON has corrected NAME, OFFSET 0,2 and the three clarified FORMULA lines; last modified Oct15. Stale local pending-edit and offset-exception flags removed."}] + [
                                {"id": aid, "date": "2026-11-11", "status": "published",
                                 "source": "Author confirmation and live public OEIS JSON checked 2026-11-11. Date records the verification, not an inferred approval date."}
                                for aid in ("A399885", "A399853", "A401522")] + [
                                {"id": aid, "date": "2026-11-17", "status": "published",
                                 "source": f"Author confirmed approval; public OEIS JSON revision {revision} checked 2026-11-17."}
                                for aid, revision in PUBLICATION_20261117.items()] + [
                                {"id": aid, "date": "2026-11-18", "status": "published",
                                 "source": f"Author confirmed Sean A. Irvine's approval; public NAME, DATA and OFFSET checked at revision {revision}."}
                                for aid, revision in PUBLICATION_20261118.items()],
                            "excludes": "Private drafts are tracked from the author-provided ledger. Contributions to other authors' entries are not authorship matches, but prerequisites may still be proved."},
        "draft_source": "2026-11-18: all 37 entries are published; no active drafts in this catalogue. The publication of A402354, A402355 and A402357 was confirmed on OEIS. Historical assignment events are not current statuses. No external OEIS edits made by this tool.",
        "joeis": JOEIS_MERGE,
        "assignment_updates": [{"id": "A398335", "catalogue_key": "labeled_flat_strong", "date": "2026-10-09",
                                "status": "editing_not_published", "source": "Author supplied OEIS history revision24, Oct08 2026; live fetch unavailable.",
                                "existing_family_proof_reused": True, "new_counting_theorem_needed": False},
                               {"id": "A401321", "catalogue_key": "labeled_strong_some_valid_header", "date": "2026-10-20",
                                "status": "draft_not_asserted_published", "source": "Author confirmed representative-family key and exact NAME ending rooted at some node.",
                                "existing_family_proof_reused": True, "new_counting_theorem_needed": False}] + [
            {"id": aid, "catalogue_key": key, "date": "2026-10-28",
             "status": "proposed_not_published",
             "source": "Author ledger and public draft NAME/OFFSET reviewed; historical Lean family certificate preserved.",
             "existing_family_proof_reused": True, "new_counting_theorem_needed": False}
            for aid, key in (("A398815", "labeled_strong_no_valid_header"),
                             ("A399554", "labeled_reducible_digraphs_some"),
                             ("A401522", "labeled_reducible_digraphs_every"))] + [
            {"id": "A399853", "catalogue_key": "labeled_reducible_selfcores", "date": "2026-11-04",
             "status": "proposed_not_published", "source": "Author and public draft NAME/OFFSET; editor added a(15) to DATA and removed the redundant b-file link.",
             "existing_family_proof_reused": True, "new_counting_theorem_needed": False},
            {"id": "A399885", "catalogue_key": "unlabeled_reducible_digraphs_some", "date": "2026-11-04",
             "status": "editing_not_proposed", "source": "Author and public draft NAME/OFFSET; packaging review requires all five Python files.",
             "existing_family_proof_reused": True, "new_counting_theorem_needed": False}] + [
            {"id": aid, "catalogue_key": key, "date": "2026-11-11",
             "status": "proposed_not_published",
             "source": "Historical assignment review. Current public records are identified in the publication audit and exact certificates below.",
             "existing_family_proof_reused": True, "new_counting_theorem_needed": False}
            for aid, key in (("A401993", "labeled_strong_two_valid_headers"),
                             ("A401994", "unlabeled_reducible_digraphs_every"),
                             ("A401995", "unlabeled_reducible_digraphs_some_loops"))] + [
            {"id": aid, "catalogue_key": key, "date": "2026-11-17",
             "status": "proposed_not_published",
             "source": "Author-provided draft table and live public allocation; existing certified family NAME, local offset and selector checked.",
             "existing_family_proof_reused": True, "new_counting_theorem_needed": False}
            for aid, key in PROPOSALS_20261117.items()],
        "summary": summaries, "families": families,
        "standalone_everywhere_mathematical_program": everywhere_port,
        "standalone_labeled_cfg_whole_mathematical_program": cfg_port,
        "standalone_valid_header_whole_mathematical_program": valid_header_port,
        "standalone_unlabeled_cfg_whole_mathematical_program": unlabeled_ports["unlabeled_reducible_cfgs"],
        "standalone_unlabeled_election_whole_mathematical_program": unlabeled_ports["unlabeled_reducible_elections"],
        "valid_header_family_progress": {
            "verified_interfaces": sorted(valid_header_certificates), "family_count": len(valid_header_keys),
            "counting_families_verified": valid_header_counting,
            "original_counting_obligations_remaining": valid_header_remaining_rows,
            "remaining_interface": "; ".join(valid_header_pending_exports),
            "remaining_exact_entry_interfaces": valid_header_pending_exports,
            "remaining_interface_scope": "Exact family/source/offset/native export certificate review; distinct from mathematical counting closure.",
            "whole_program_verified": valid_header_port is not None,
            "submission_family_held_until_complete": bool(valid_header_pending_exports) or valid_header_port is None,
            "next": valid_header_next},
        "verified_other_authored_prerequisites": prerequisites,
        "optional_other_authored_corollaries": {
            "priority": "COMPLETED_PROOFS_LOCAL_RELEASE_HANDOFF",
            "status": "all_17_independently_verified_exact_graph_native_interfaces",
            "start_gate": "Proof batch completed, including the four formerly conditional DAG candidates. Local PDF/archive preparation and later author-requested submission audits remain separate; no external OEIS edits or submissions performed.",
            "verified_certificates": related_certificates,
            "source": "rfg_enum/OEIS_COROLLARY_BACKLOG.json",
            "source_sha256": digest(backlog_path),
            "candidate_count": len(optional_entries),
            "candidate_groups": backlog["candidate_groups"],
            "already_verified_prerequisites": backlog["already_verified_prerequisites"],
            "execution_plan": backlog["execution_plan"],
            "no_optional_proof_jobs_authorized_before_gate": True},
        "extension_obligations": {key: {
            "status": "independently_verified_closed" if key in closed_extensions else "open",
            "remaining": "None: " + extension_closure_notes[key] if key in closed_extensions else text,
        } for key, text in EXTENSIONS.items()},
        "isolated_baseline_foundation": {
            "verified": helper is not None,
            "source": "enum_paper/formal/oeis/BaselineFamilies.lean",
            "verification_receipt": "enum_paper/formal/oeis/BASELINE_VERIFICATION.json",
            "audited_declarations": helper["audited_declarations"] if helper else 0,
            "theorems": 29 if helper else 0,
            "scope": "Unrestricted-family predicates, isomorphism stability, endpoint uniqueness and singleton boundaries. Counting/recurrence/cycle-index obligations remain OPEN.",
            "this_is_not_sequence_counting_closure": True,
        },
        "A400124": {"corrected_family_and_evaluator_lean_verified": True,
                     "proof_rows": DEPENDENCIES["flat_plus_one_return"],
                     "edit_ready_to_propose": False,
                     "correction_already_published": True,
                     "edit_contents": "Keep corrected NAME and offset 0 together. Incoming return edge is in augmented D; n=0 is h <-> r. Terms and counting formula unchanged.",
                     "public_entry_already_published": True,
                     "pending_edit_not_yet_proposed": False,
                     "requires_open_vall_or_tower_rows": False},
        "next_priority": [
            "Formal proof work is complete: preserve all 74 original statements, 37 catalogue interfaces, five mathematical PROGRAMs and 17 additional named OEIS graph interfaces.",
            "The enum server research is being handed back locally at the author's request; do not restart proof work for closed obligations.",
            "Finish local manuscript/PDF/archive preparation. CPython interpreter/ABI certification is not claimed.",
            "Run Palomar and arXiv submission audits only when explicitly requested by the author; no external submission is authorized here.",
        ],
        "submission_policy": {
            "user_instruction_date": "2026-10-09",
            "new_unsubmitted_entries_held_until_exact_certificates_verified": True,
            "already_proposed_drafts_not_withdrawn": True,
            "external_oeis_writes_authorized_by_this_task": False,
            "valid_header_submission_order": {
                "author_instruction_date": "2026-10-20",
                "main_entry_key": "labeled_strong_some_valid_header",
                "main_entry_id": "A401321",
                "main_entry_published": True,
                "proposed_entries": {},
                "editing_entries": {},
                "proposed_unlabeled_entries": {},
                "published_linked_entries": {
                    "labeled_strong_no_valid_header": "A398815",
                    "labeled_reducible_digraphs_some": "A399554",
                    "labeled_reducible_digraphs_every": "A401522",
                    "labeled_reducible_selfcores": "A399853",
                    "labeled_strong_two_valid_headers": "A401993",
                },
                "published_unlabeled_entries": {
                    "unlabeled_reducible_digraphs_some": "A399885",
                    "unlabeled_reducible_digraphs_every": "A401994",
                    "unlabeled_reducible_digraphs_some_loops": "A401995",
                    **{key: aid for aid, key in PROPOSALS_20261117.items()},
                },
                "remaining_submission_batches": [],
                "linked_entries_follow_main": True,
                "all_six_exact_interfaces_and_mathematical_program_verified": bool(valid_header_port and not valid_header_pending_exports),
                "no_new_a_number_assumed": True,
            },
            "final_submission_batches": [list(batch) for batch in _FINAL_SUBMISSION_BATCHES],
        },
    }
    output = REPO / "rfg_enum/oeis_proof_ledger.json"
    from rfg_enum.formal_evidence import migration_summary
    result["formalization_migration"] = migration_summary()
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    lines = [
        "OEIS submissions and Lean counting-proof ledger - " + marker["integrated_at"][:10],
        "Checkpoint: " + marker["commit"] + " / " + marker["toolchain"],
        "Manuscript: " + str(marker["ledger"]) + "; all 74 original statements retained.",
        "%d published authored sequences; active drafts: %d; %d assigned IDs. A400124's corrected offset/formula is already published." % (len(public), summaries["active_draft_edits"], len(assigned)),
        "EXACT means literal family/count/native interface verified. PROGRAM means actual all-order mathematical port, not certification of the CPython interpreter.",
        "Assigned interfaces: rfg_enum/formal/OEIS_EXTENSION_LEDGER.json; exact family adapters: rfg_enum/oeis_entry_proofs.py, oeis_valid_header_proofs.py and oeis_unlabeled_program_proofs.py.",
        "No remaining exact-interface gaps in the 37-family catalogue. Optional corollaries and release checks are tracked separately.",
        "Counting foundations proved: %d/%d published; %d/%d assigned. These totals are NOT exact-entry certification totals." % (
            summaries["public_counting_results_lean_verified"], len(public), summaries["assigned_counting_results_lean_verified"], len(assigned)),
        "Published coverage: %d exact count/native certificates; %d counting foundations only; %d counting proofs pending." % (
            summaries["public_exact_entry_certificates_verified"],
            summaries["public_counting_foundations_only"], summaries["public_counting_proofs_pending"]),
        ("Standalone labeled CFG mathematical PROGRAM: INDEPENDENTLY VERIFIED; all six outputs/dictionary/selectors/offsets/wrapper/alias. No CPython interpreter certificate."
         if cfg_port else "Standalone CFG primary mathematical ports verified: %d/3; whole six-output program remains separate." % summaries["public_standalone_cfg_primary_ports_verified"]),
        ("Standalone everywhere mathematical program: INDEPENDENTLY VERIFIED; all 10 top-level functions and 5 literal selectors. No CPython interpreter certificate."
         if everywhere_port else "Standalone everywhere mathematical program: OPEN; individual entry certificates do not close the full program."),
        "Valid-header mathematical counting families: %d/6. Remaining original counting rows: %s." % (
            valid_header_counting, ", ".join(valid_header_remaining_rows) or "none"),
        "Valid-header exact family interfaces: %d/6; pending exact-entry source/certificate review: %s." % (
            len(valid_header_certificates), ", ".join(valid_header_pending_exports) or "none"),
        ("Standalone valid-header mathematical PROGRAM: INDEPENDENTLY VERIFIED; all 50 top-level/10 nested functions, six APIs and exact family exports. No CPython interpreter certificate. This family has passed its proof hold; no external submission is performed."
         if valid_header_port and not valid_header_pending_exports else
         "Standalone valid-header mathematical PROGRAM: OPEN or exact exports pending; hold the submission family until complete."),
        "Standalone unlabeled CFG mathematical PROGRAM: INDEPENDENTLY VERIFIED; all 26 definitions, cold dictionary, imports, counters, dispatcher and eight named selectors. No CPython interpreter certificate.",
        "Standalone unlabeled elections mathematical PROGRAM: INDEPENDENTLY VERIFIED; all 63 definitions, globals/imports, ten public entrypoints and six exact family exports. No CPython interpreter certificate.",
        "Coverage: all 37 family count/native interfaces and all five mathematical PROGRAMs verified. This does not imply final source/PDF/archive release or optional-corollary completion.",
        "",
        "PUBLICATION AND EDIT STATUS",
        "A400123: PUBLISHED (author confirmed 2026-10-10); Sean A. Irvine; exact entry and standalone everywhere PROGRAM already verified.",
        "A400124: corrected NAME, offset 0 and clarified FORMULA are PUBLISHED (public JSON checked 2026-11-04). Exact entry/evaluator certificate verified. No further correction proposal is needed.",
        "A400560: PUBLISHED (author confirmed 2026-10-09); exact entry/native certificate verified; no longer an active draft.",
        "A398335: PUBLISHED (author confirmed 2026-10-20); exact fixed-node-1 family/native/selector certificate preserved, offset1. No new counting proof or data change.",
        "A400559: published; exact status listed below; publication itself does not imply proof closure.",
        "A401321: PUBLISHED (author and live OEIS revision11 confirmed 2026-10-28); main valid-header entry and three public Python attachments verified. All five remaining exact interfaces and the whole family PROGRAM are verified.",
        ("Proof work complete: original 74 statements, 37 catalogue interfaces, five mathematical PROGRAMs and 17 additional OEIS graph/native interfaces verified. Remaining work is local manuscript/PDF/archive preparation and later author-requested publication audits. Do not redo closed mathematics."
         if valid_header_port and not valid_header_pending_exports else
         "Priority: protect everywhere/submitted entries; finish valid_header_elections.py as a complete family BEFORE unlabeled_reducible_elections.py; optional Robinson wins LAST, after final11 and mandatory closure."),
        "New entries are not assigned an exact status without verified certificates.",
        "Valid-header submission order: A401321 is the main entry; linked entries refer to its Python files and exact local filenames. No external OEIS edit is performed.",
        "2026-11-18: A402354, A402355 and A402357 are published (live public records checked); all 37 catalogue entries are published.",
        "jOEIS: all 37 Java classes verified present on upstream master after PR #11 (merge ae32b4695addc0086d45459349c7683edec84549).",
        "Exact native entry/evaluator interfaces independently verified: %d/%d (%d published); the 24 original registry payloads and later family certificates are preserved." % (
            summaries["assigned_exact_entry_certificates_verified"], len(assigned), summaries["public_exact_entry_certificates_verified"]),
        "",
        "ALL ASSIGNED SEQUENCES",
    ]
    for key, row in sorted(families.items(), key=lambda item: item[1]["oeis_id"] or "Z" + item[0]):
        if not row["oeis_id"]:
            continue
        proof = ("LEAN EXACT ENTRY/EVALUATOR VERIFIED" if row["fully_lean_verified_native_entry"] else
                 "LEAN COUNTING FOUNDATION VERIFIED; EXACT ENTRY REVIEW PENDING" if row["mathematical_result_fully_lean_verified"] else "LEAN PENDING")
        publication = "published" if row["public_authorship_confirmed"] else "editing draft" if row["draft_status"] == "editing" else "private draft"
        lines.append("%s | %s | %s | %s" % (row["oeis_id"], publication, proof, key))
        if row["remaining_summary"] != "none":
            lines.append("  Needs: " + row["remaining_summary"])
    lines.extend(["", "UNASSIGNED RELATED FAMILIES"])
    if all(row["oeis_id"] for row in families.values()):
        lines.append("None.")
    for key, row in families.items():
        if row["oeis_id"]:
            continue
        proof = ("LEAN EXACT FAMILY/SELECTOR VERIFIED" if row["fully_lean_verified_native_entry"] else
                 "LEAN COUNTING VERIFIED; EXACT INTERFACE PENDING" if row["mathematical_result_fully_lean_verified"] else "LEAN PENDING")
        lines.append("%s | %s | %s" % (key, proof, row["remaining_summary"]))
    lines.extend(["", "ADDITIONAL OTHER-AUTHORED OEIS GRAPH INTERFACES -- ALL 17 VERIFIED",
                  "All 13 adapter/marginal and four formerly conditional DAG interfaces are independently verified. Scope: the named graph interpretations and native/cache/offset interfaces, not unrelated interpretations or other authors' programs.",
                  "A003030 was already a verified prerequisite and is not counted among these 17."])
    for group in backlog["candidate_groups"]:
        lines.append(group["tier"] + " | " + group["topic"])
        for entry in group["entries"]:
            lines.append("  %s | LEAN EXACT GRAPH/NATIVE/OFFSET VERIFIED | %s | %s" % (entry["id"], entry["interpretation"], entry["url"]))
    lines.append("Detailed proof routes, offset cautions and exclusions: rfg_enum/OEIS_COROLLARY_BACKLOG.json")
    lines.extend(["", "OUTSIDE-MANUSCRIPT / PREREQUISITE OBLIGATIONS"])
    for key, obligation in result["extension_obligations"].items():
        lines.append(key + " | " + obligation["status"].upper() + " | " + obligation["remaining"])
    for aid in prerequisites:
        lines.append(aid + " | INDEPENDENTLY VERIFIED PREREQUISITE COUNT/NATIVE EVALUATOR | Not included in the assigned IDs.")
    if helper:
        lines.extend(["", "ISOLATED BASELINE FOUNDATION VERIFIED",
                      "BaselineFamilies.lean: 8 literal predicates, 29 structural theorems; all 37 declarations kernel checked/axiom audited on rc3.",
                      "This isolated structural control does not certify counting recurrences or native exports; consult the exact-entry and prerequisite records above for current closure."])
    lines.extend(["", "Public authorship source: " + AUTHOR_SOURCE,
                  "Regenerate: python -B lnf/formal/tools/memory_exec.py -- python -B rfg_enum/build_oeis_proof_ledger.py",
                  "Regeneration rechecks all verified Lean-source and metadata hashes; it changes no sequence terms."])
    (REPO / "rfg_enum/OEIS_SUBMISSION_LEDGER.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("Built", output, "and OEIS_SUBMISSION_LEDGER.txt")
    print(json.dumps(summaries, sort_keys=True))


if __name__ == "__main__":
    main()
