"""Bind the current ordinary BFS citation clarification to frozen paper claims.

The previous frontier ZIP and its receipts stay byte-for-byte unchanged.
This addendum proves that the new private source ZIP changes only two
related-work passages, outside all mathematical and algorithm environments.
"""

import argparse
import hashlib
import json
from pathlib import Path

from check_current_manuscript_alignment import ROOT, archive_pair

OUT = ROOT / "bfs/verification/current_manuscript_alignment_citation_20261125.json"
PREVIOUS = "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-frontier-2026-11-25.zip"
CURRENT = "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip"
LIVE = "bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex"

BEFORE_CHECHIK = ("Chechik et al. further obtained\n"
                  "a randomized decremental algorithm that maintains SSR together with SCC information in\n")
AFTER_CHECHIK = ("Chechik et al. further obtained\n"
                 "randomized decremental algorithms for SSR and SCC in\n")
BEFORE_FRANCIOSA = ("$O(n+m)$ space \\cite{FRANCIOSA2001201}. This provides a semi-dynamic baseline.\n")
AFTER_FRANCIOSA = ("$O(n+m)$ space \\cite{FRANCIOSA2001201}. Here $m$ is the final edge count for\n"
                   "insertions and the initial edge count for deletions. This provides a\n"
                   "semi-dynamic baseline.\n")


def render() -> dict:
    entry, before, after = archive_pair(PREVIOUS, CURRENT, "dynamicbfs.tex", LIVE)
    if before.count(BEFORE_CHECHIK) != 1 or before.count(BEFORE_FRANCIOSA) != 1:
        raise ValueError("reviewed literature anchors changed")
    if before.replace(BEFORE_CHECHIK, AFTER_CHECHIK).replace(BEFORE_FRANCIOSA, AFTER_FRANCIOSA) != after:
        raise ValueError("unreviewed TeX difference")
    if entry["changed_members"] != ["dynamicbfs.tex"]:
        raise ValueError("unexpected archive member changed")
    if not all(item["byte_identical"] for item in entry["math_environments"].values()):
        raise ValueError("mathematical environment changed")
    prior = ROOT / "bfs/verification/current_manuscript_alignment_20261125.json"
    return {
        "date": "2026-11-25",
        "status": "ordinary_citation_clarifications_outside_math_environments",
        "prior_alignment_receipt": str(prior.relative_to(ROOT)).replace("\\", "/"),
        "prior_alignment_sha256": hashlib.sha256(prior.read_bytes()).hexdigest(),
        "ordinary_bfs": entry,
        "exact_edits": [
            "Chechik et al. are described as giving algorithms for SSR and SCC, without asserting one simultaneous data structure.",
            "Franciosa et al.'s m is specified as final edge count for insertions and initial edge count for deletions."
        ],
        "limitation": "This compares paper text and ZIP members; the unchanged Lean proof receipts remain tied to their original source hashes."
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("citation alignment receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("current ordinary citation edits preserve all mathematical environments")


if __name__ == "__main__":
    main()
