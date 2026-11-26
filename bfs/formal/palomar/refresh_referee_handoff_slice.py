"""Bind the current private manuscripts, code evidence and proof replay."""

from __future__ import annotations

import argparse
import json

import refresh_referee_handoff as base


OUT = base.ROOT / "bfs/formal/palomar/referee-handoff-214.json"
INPUTS = {
    **base.INPUTS,
    "ordinary_arxiv_zip": "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip",
    "ordinary_pdf": "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/dynamicbfs-texlive2025-shipping.pdf",
    "lexbfs_arxiv_zip": "bfs_paper/dynlexbfs-arxiv-source-empirical-2026-11-25.zip",
    "lexbfs_pdf": "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/dynlexbfs-empirical-texlive2025-shipping.pdf",
    "lexbfs_kernel_receipt": "bfs/formal/paper/evidence/fresh_replay_166/receipt.json",
    "source_alignment": "bfs/verification/current_manuscript_alignment_empirical_20261125.json",
    "claim_environment_crosswalk": "bfs/verification/current_claim_environments_empirical_20261125.json",
    "ordinary_citation_review": "bfs/formal/palomar/ordinary-arxiv-citation-review-205.json",
    "nanoda_formatted_full_export": "bfs/formal/palomar/lexbfs/nanoda-formatted-guard-full-export-204.json",
    "arxiv_pdf_builds": "bfs/formal/palomar/arxiv-build-212.json",
    "lexbfs_arxiv_pdf_build": "bfs/formal/palomar/arxiv-lexbfs-empirical-214.json",
    "lexbfs_arxiv_static": "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/lexbfs-empirical-static.json",
    "current_code_supplement": "bfs/verification/current_code_supplement_214.json",
    "proof_source_candidates": "bfs/formal/palomar/local-source-candidates-210.json",
    "staged_palomar_commits": "bfs/formal/palomar/candidate-staging-213.json",
    "staged_palomar_intake": "bfs/formal/palomar/staged-intake-213.json",
}


def render() -> dict:
    original_inputs = base.INPUTS
    try:
        base.INPUTS = INPUTS
        result = base.render()
    finally:
        base.INPUTS = original_inputs
    result["previous_receipt"] = "bfs/formal/palomar/referee-handoff-213.json"
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("private referee handoff is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("private referee handoff: OK")


if __name__ == "__main__":
    main()
