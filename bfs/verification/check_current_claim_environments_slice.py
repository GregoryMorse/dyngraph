"""Rebuild the current claim environment crosswalk for the new LexBFS ZIP."""

import check_current_claim_environments as base

base.OUT = base.ROOT / "bfs/verification/current_claim_environments_slice_20261125.json"
base.PAPERS["LEX"] = (
    "bfs_paper/dynlexbfs.tex",
    "bfs_paper/dynlexbfs-arxiv-source-slice-verified-2026-11-25.zip",
    "dynlexbfs.tex",
)
base.PAPERS["BFS"] = (
    "bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex",
    "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip",
    "dynamicbfs.tex",
)


if __name__ == "__main__":
    base.main()
