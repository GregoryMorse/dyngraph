"""Check the one reviewed LexBFS slice-tree correction against both ZIPs.

The prior source ZIP and earlier receipts are preserved. This only compares
the current private manuscript bytes and identifies the changed definition.
"""

import argparse
import hashlib
import json

from check_current_manuscript_alignment import ROOT, archive_pair


OUT = ROOT / "bfs/verification/current_manuscript_alignment_slice_20261125.json"
PREVIOUS = "bfs_paper/dynlexbfs-arxiv-source-slop-cleaned-2026-11-25.zip"
CURRENT = "bfs_paper/dynlexbfs-arxiv-source-slice-verified-2026-11-25.zip"
LIVE = "bfs_paper/dynlexbfs.tex"
BEFORE = ("vertex, is the \\emph{slice tree} $S(\\sigma,G)$.  The conventional\n"
          "ordered slice-decomposition tree of~\\cite{CorneilHPT24}, which places\n"
          "a slice's first vertex as the first child of its slice node, is\n"
          "recovered in linear time by attaching each node's label vertex as its\n"
          "first leaf child.\n")
AFTER = ("vertex, is the \\emph{slice tree} $S(\\sigma,G)$.  The first-leaf-child\n"
         "presentation used for ordered slice-decomposition trees\n"
         "in~\\cite{CorneilHPT24} is obtained in linear time by attaching each\n"
         "node's label vertex as its first leaf child.  This conversion changes\n"
         "only the representation of the slice family defined here.\n")


def render() -> dict:
    entry, before, after = archive_pair(PREVIOUS, CURRENT, "dynlexbfs.tex", LIVE)
    if before.count(BEFORE) != 1 or before.replace(BEFORE, AFTER) != after:
        raise ValueError("unreviewed LexBFS manuscript difference")
    if entry["changed_members"] != ["dynlexbfs.tex"]:
        raise ValueError("unexpected changed arXiv source member")
    if [k for k, v in entry["math_environments"].items()
            if not v["byte_identical"]] != ["definition"]:
        raise ValueError("unexpected changed mathematical environment")
    prior = ROOT / "bfs/verification/current_manuscript_alignment_citation_20261125.json"
    return {
        "date": "2026-11-25",
        "status": "single_lexbfs_slice_definition_correction_checked",
        "prior_alignment_receipt": prior.relative_to(ROOT).as_posix(),
        "prior_alignment_sha256": hashlib.sha256(prior.read_bytes()).hexdigest(),
        "lexbfs": entry,
        "changed_claim_id": "LEX:context:def:slicetree",
        "exact_edit": "The cited first-leaf-child presentation is identified as a representation conversion of the paper's rooted directed slice family, without importing undirected modular-decomposition properties.",
        "lean_bridge": "DynamicLexBFS.PaperConventionalSlice.recorded_conversion",
        "limitation": "Text and ZIP identity only. The Lean claim needs its separate source-bound kernel receipt."
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("slice alignment receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("single LexBFS slice-tree definition change matches the reviewed ZIP")


if __name__ == "__main__":
    main()
