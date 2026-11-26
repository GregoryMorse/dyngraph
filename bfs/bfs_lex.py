"""
bfs_lex.py -- the two INDEPENDENT ORACLES used by every validation in
this package:

  is_lex_bfs   the directed four-point condition (Definition 4 of the
               manuscript), including the M0 fix that makes it exactly
               equivalent to replay-validity (verified exhaustively on
               all digraphs n<=4 over all root-first orders);
  do_lex_bfs   the reference static lex BFS whose traversal
               build_certificate mirrors step for step and whose
               levels/boundaries _validate_state compares against.

Provenance note (artifact trim): this module originally also carried
the exploratory dynamic-repair heuristics developed before the pivot
tree ("preserve or reconstruct a flat partition and patch it").  That
prototype was superseded by lex_cert.py. Transposability in a fixed
LexBFS order is not an equivalence relation (the manuscript's
transposability proposition), so one partition into freely
exchangeable classes cannot encode all such swaps. This does not rule
out partition-based dynamic algorithms in general: the current code
itself uses partition refinement, annotated with the pivot tree.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(              # repo root: graph
    os.path.dirname(os.path.abspath(__file__))))

import graph
from bfs_tree import BFSTree


# ── Oracle 1: is_lex_bfs (directed four-point condition) ─────────────────────

def is_lex_bfs(bfs_int, bfs_revint, pred, not_lex=False):
    """Check if bfs_revint is a valid lex BFS order w.r.t. pred.

    M0 fix (see lex_cert.py): the loop must include ia = len(bfs_revint),
    otherwise the node at the LAST position is never checked as `a` and
    invalid orders like (1,3,2) on 1->2->3 are accepted.  With this fix
    the 4-point condition is exactly equivalent to replay-validity
    (verified exhaustively on all digraphs n<=4, all root-first orders).
    """
    for ia in range(len(bfs_revint), 0, -1):
        a = bfs_revint[ia]
        for c in pred[a]:
            if not c in bfs_int:
                continue
            ic = bfs_int[c]
            if ic > ia:
                continue
            for ib in range(ic + 1, ia):
                b = bfs_revint[ib]
                if c in pred[b]:
                    continue
                if any(bfs_int[d] < ic and (not_lex or not d in pred[a])
                       for d in pred[b] if d in bfs_int):
                    continue
                return False
    return True


# ── Oracle 2: do_lex_bfs (reference; consumes the PartitionRefinement) ───────

def do_lex_bfs(virtual_root, succ, pred):
    """Reference lex BFS. Consumes the PartitionRefinement (pops items)."""
    eT = BFSTree(virtual_root, use_depth=True)
    bfs_int, bfs_revint, bfs_level = {}, {}, [1]
    parts, t, reachable = graph.PartitionRefinement(succ.keys()), 1, {virtual_root}
    parts.split(virtual_root)
    while True:
        x = parts.pop()
        bfs_int[x] = t
        bfs_revint[t] = x
        if x != virtual_root and bfs_revint[t - 1] != virtual_root and \
           eT.level[x] != eT.level[bfs_revint[t - 1]]:
            bfs_level.append(t - 1)
        t += 1
        priors = {}
        for y in succ[x]:
            if x == y:
                continue
            reachable.add(y)
            s = parts.find(y)
            if not s is None:
                if not y in eT.pred:
                    eT.add_node(y)
                    eT.add_edge(x, y)
                if s in priors:
                    parts.move(y, priors[s])
                else:
                    priors[s] = parts.split(y)
        x = parts.next(None)
        if x is None or not x in reachable:
            break
    assert is_lex_bfs(bfs_int, bfs_revint, pred)
    return eT, bfs_int, bfs_revint, bfs_level
