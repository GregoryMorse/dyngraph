"""Bind the citation-reviewed ordinary BFS source to a fresh private handoff."""

from __future__ import annotations

import argparse
import json

import refresh_referee_handoff as base


OUT = base.ROOT / "bfs/formal/palomar/referee-handoff-206.json"
INPUTS = {
    **base.INPUTS,
    "ordinary_arxiv_zip": "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip",
    "ordinary_pdf": "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-citation-reviewed-2026-11-25.pdf",
    "source_alignment": "bfs/verification/current_manuscript_alignment_citation_20261125.json",
    "claim_environment_crosswalk": "bfs/verification/current_claim_environments_citation_20261125.json",
    "ordinary_citation_review": "bfs/formal/palomar/ordinary-arxiv-citation-review-205.json",
    "nanoda_formatted_full_export": "bfs/formal/palomar/lexbfs/nanoda-formatted-guard-full-export-204.json",
}


def render() -> dict:
    original_inputs = base.INPUTS
    try:
        base.INPUTS = INPUTS
        result = base.render()
    finally:
        base.INPUTS = original_inputs
    result["previous_receipt"] = "bfs/formal/palomar/referee-handoff-202.json"
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("citation-reviewed referee handoff is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("citation-reviewed private referee handoff: OK")


if __name__ == "__main__":
    main()
