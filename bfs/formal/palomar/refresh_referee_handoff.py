"""Bind the private current reviewer brief to its exact local inputs."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
BRIEF = ROOT / "bfs_paper/palomar_review_metadata/REVIEWER_BRIEF.md"
OUT = ROOT / "bfs/formal/palomar/referee-handoff-202.json"
INPUTS = {
    "ordinary_arxiv_zip": "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-frontier-2026-11-25.zip",
    "lexbfs_arxiv_zip": "bfs_paper/dynlexbfs-arxiv-source-slop-cleaned-2026-11-25.zip",
    "ordinary_pdf": "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/ordinary-frontier-shipping.pdf",
    "lexbfs_pdf": "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/lexbfs-slop-cleaned-shipping.pdf",
    "ordinary_claim_map": "bfs/formal/ordinary/PAPER_CLAIMS.md",
    "lexbfs_claim_map": "bfs/formal/paper/LEXBFS_CLAIMS.md",
    "ordinary_kernel_receipt": "bfs/formal/ordinary/evidence/r05-paper-cuts/receipt.json",
    "lexbfs_kernel_receipt": "bfs/formal/paper/evidence/fresh_replay_165/receipt.json",
    "source_alignment": "bfs/verification/current_manuscript_alignment_20261125.json",
    "claim_environment_crosswalk": "bfs/verification/current_claim_environments_20261125.json",
    "proof_source_candidates": "bfs/formal/palomar/local-source-candidates-189.json",
    "checker_patch_trial": "bfs/formal/palomar/lexbfs/nanoda-rc3-guard-bisect-199.json",
    "checker_test_and_controls": "bfs/formal/palomar/lexbfs/nanoda-rc3-guard-validation-200.json",
}


def describe(relative: str) -> dict:
    path = ROOT / relative
    data = path.read_bytes()
    return {"path": relative, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


def render() -> dict:
    text = BRIEF.read_text(encoding="utf-8")
    destinations = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    local = [value for value in destinations if not value.startswith(("https://", "http://"))]
    missing = [value for value in local if not (BRIEF.parent / value).resolve().is_file()]
    if missing:
        raise ValueError(f"broken reviewer-brief links: {missing}")
    inputs = {name: describe(relative) for name, relative in INPUTS.items()}
    claim_ledger = json.loads((ROOT / "bfs/COMPLETION_LEDGER.json").read_text(encoding="utf-8"))
    if not claim_ledger["whole_paper_verified"] or claim_ledger["counts"]["newly_proved_claims"] != 86:
        raise ValueError("mathematical completion ledger no longer matches this handoff")
    return {
        "date": "2026-11-25",
        "status": "current_private_referee_handoff_prepared_not_sent",
        "reviewer_brief": describe("bfs_paper/palomar_review_metadata/REVIEWER_BRIEF.md"),
        "local_brief_links_checked": len(local),
        "local_brief_links_resolve": True,
        "inputs": inputs,
        "math_scope": "The two corrected mathematical manuscripts and their Lean statement maps; no Python interpreter, compiler or ABI certification",
        "independent_human_report_received": False,
        "arxiv_uploads_completed": False,
        "public_proof_commits_pinned": False,
        "protected_lexbfs_checker_disposition_received": False,
        "previous_receipt": "bfs/formal/palomar/referee-handoff-201.json",
        "previous_receipt_preserved": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("current referee-handoff receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("current private referee handoff: OK")


if __name__ == "__main__":
    main()
