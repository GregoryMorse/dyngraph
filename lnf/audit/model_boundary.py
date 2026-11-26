"""Regression corpus of minimized multi-source (virtual-root) counterexamples.

Historically this file documented the REACHABLE-MODEL BOUNDARY: outside the reachable
update model the dynamic algorithms diverged from the offline oracle. That boundary no
longer exists. The general (virtual-root) rewrite -- multi-ancestor closure-validated
insertion, the unified re-hang repair (_rehang_repair: clear affected header chains,
recompute affected loops innermost-first, discover at re-attachment ancestors), header
demotion, and symmetric insertion/deletion rejection of irreducibility-inducing edge
ops in the reducible pipeline -- makes every case below PASS with a per-op oracle
comparison. The cases are kept as a fast regression gate; each one is the delta-debug
minimal witness of a distinct defect class that was fixed."""
import os, sys
os.environ.setdefault("LNF_MODULE", "lnf_all")
import shrink_driver  # replay() drives the dynamic pipeline with per-op oracle checks

FIXED_CASES = [
    ("red", [(2, 1), (1, 2)],
     "insertion across entry components; old tree-edge precheck wrongly rejected"),
    ("red", [(3, 12), (7, 3), (12, 7)],
     "3-cycle across entry components; multi-ancestor discovery"),
    ("red", [(5, 3), (3, 5), (1, 3)],
     "insertion into a multi-source component re-roots its loop (header migrates)"),
    ("red", [(10, 4), (6, 4), (4, 6)],
     "probe must judge reducibility relative to the maintained jungle"),
    ("red", [(6, 7), (7, 9), (9, 5), (10, 4), (5, 10), (4, 6), (1, 9)],
     "re-hang dissolves a loop whose member ancestry survives (stale membership)"),
    ("red", [(5, 9), (10, 5), (9, 4), (4, 3), (3, 10), (1, 7), (7, 3)],
     "re-hang re-roots a loop; dissolved header's members re-headed by recomputation"),
    ("red", [(6, 7), (7, 9), (9, 5), (10, 4), (6, 4), (5, 10), (4, 6), (1, 9)],
     "nested loop discovered inside re-hung subtree; dissolved-chain seeds"),
    ("red", [(4, 8), (8, 10), (10, 5), (1, 6), (4, 5), (5, 4), (6, 10)],
     "pulled-closure re-hang reverses two back edges at once"),
    ("red", [(6, 7), (9, 8), (8, 6), (7, 9), (6, 4), (4, 6), (1, 9)],
     "loop SHRINKS (loses one of several back edges); body recomputation evicts"),
    ("red", [(3, 1), (1, 4), (6, 1), (4, 6), (1, 7), (7, 3)],
     "deletion-side repair after re-attachment (dec mirror of the re-hang repair)"),
    ("red", [(2, 6), (3, 5), (1, 3), (8, 9), (6, 5), (9, 2), (6, 1), (5, 8)],
     "deletion re-hang with multi-component interaction"),
    ("red", [(10, 3), (1, 5), (5, 9), (10, 5), (9, 4), (4, 3), (3, 10)],
     "deletion whose oracle state is irreducibility-adjacent (rejection semantics)"),
    ("red", [(3, 7), (6, 2), (2, 7), (7, 5), (2, 3), (5, 6)],
     "deletion in a multi-source state (former F3 class)"),
    ("red", [(1, 8), (7, 9), (8, 9), (7, 1), (9, 7)],
     "deletion re-hang pulling the root's component"),
    ("irr", [(10, 4), (6, 4), (4, 6)],
     "former F3: deletion leaving a stale loop when target was a separate entry component"),
    ("irr", [(9, 7), (7, 5), (3, 9), (5, 3)],
     "former F3: stale header after deletion in a multi-source state"),
]

def main():
  for mode, edges, desc in FIXED_CASES:
    fail = shrink_driver.replay(edges, mode)
    print("%s %s: %s -> %s" % (mode, desc, edges, "PASS" if fail is None else "REGRESSION: " + str(fail)))
    assert fail is None, "regression: " + desc
  print("model boundary corpus: all %d cases PASS (the reachable-model boundary is gone)" % len(FIXED_CASES))

if __name__ == "__main__":
  main()
