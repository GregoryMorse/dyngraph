"""Check the current citation-reviewed private ZIP against the claim ledger.

The earlier crosswalk remains frozen for its earlier source ZIP.
"""

import check_current_claim_environments as base

base.OUT = base.ROOT / "bfs/verification/current_claim_environments_citation_20261125.json"
base.PAPERS["BFS"] = (
    "bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex",
    "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip",
    "dynamicbfs.tex",
)


if __name__ == "__main__":
    base.main()
