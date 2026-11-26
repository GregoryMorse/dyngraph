"""Map phrases to published page numbers (first page is 88)."""
import sys

pages = open(sys.argv[1], encoding="utf-8").read().split("\f")
phrases = [
    "A strongly connected component", "This leaves single node", "m  n2", "more dense a graph",
    "addition of transitive closure", "reducing it to quadratic", "Bernstein et al.", "virtual root",
    "rank specified by order", "Self-loops are considered", "Only the predecessor adjacency",
    "merely requires a query", "Table 1. Maintained", "nuutilaReachSCC implements",
    "Algorithm 1 Incremental", "Algorithm 2 Decremental", "Firstly self-loops",
    "Graph nodes are visited only once", "inverse Ackermann", "In the incremental case, merging",
    "reachFrom", "This still makes the worst case", "requiring n2 set union", "requiring  n2  set  union",
    "worst-case space complexity", "worst case storage and time", "simple set operation equivalences",
    "reverse reachability", "complete DAG whose", "i7-9750H", "sendmail", "Unsurprisingly in all",
    "Appendix A: Example", "do not reach component 4", "all of them are included",
    "Appendix B: Batching", "self-loops should be filtered", "intermixed batching",
    "Appendix C: Random", "guarantees at least one non-trivial", "A graph is said to be connected",
]
for phrase in phrases:
    hits = [88 + i for i, p in enumerate(pages) if phrase in " ".join(p.split())]
    print(f"{phrase!r}: {hits}")
