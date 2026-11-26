PASS: both directions and both LNF variants, default seeded suites
n=2: 16 labeled digraphs (all on fixed V, incl. multi-source and the empty graph), 46 replays oracle-checked per-op, 0 failures
n=3: 512 labeled digraphs (all on fixed V, incl. multi-source and the empty graph), 1952 replays oracle-checked per-op, 0 failures
red insertion across entry components; old tree-edge precheck wrongly rejected: [(2, 1), (1, 2)] -> PASS
red 3-cycle across entry components; multi-ancestor discovery: [(3, 12), (7, 3), (12, 7)] -> PASS
red insertion into a multi-source component re-roots its loop (header migrates): [(5, 3), (3, 5), (1, 3)] -> PASS
red probe must judge reducibility relative to the maintained jungle: [(10, 4), (6, 4), (4, 6)] -> PASS
red re-hang dissolves a loop whose member ancestry survives (stale membership): [(6, 7), (7, 9), (9, 5), (10, 4), (5, 10), (4, 6), (1, 9)] -> PASS
red re-hang re-roots a loop; dissolved header's members re-headed by recomputation: [(5, 9), (10, 5), (9, 4), (4, 3), (3, 10), (1, 7), (7, 3)] -> PASS
red nested loop discovered inside re-hung subtree; dissolved-chain seeds: [(6, 7), (7, 9), (9, 5), (10, 4), (6, 4), (5, 10), (4, 6), (1, 9)] -> PASS
red pulled-closure re-hang reverses two back edges at once: [(4, 8), (8, 10), (10, 5), (1, 6), (4, 5), (5, 4), (6, 10)] -> PASS
red loop SHRINKS (loses one of several back edges); body recomputation evicts: [(6, 7), (9, 8), (8, 6), (7, 9), (6, 4), (4, 6), (1, 9)] -> PASS
red deletion-side repair after re-attachment (dec mirror of the re-hang repair): [(3, 1), (1, 4), (6, 1), (4, 6), (1, 7), (7, 3)] -> PASS
red deletion re-hang with multi-component interaction: [(2, 6), (3, 5), (1, 3), (8, 9), (6, 5), (9, 2), (6, 1), (5, 8)] -> PASS
red deletion whose oracle state is irreducibility-adjacent (rejection semantics): [(10, 3), (1, 5), (5, 9), (10, 5), (9, 4), (4, 3), (3, 10)] -> PASS
red deletion in a multi-source state (former F3 class): [(3, 7), (6, 2), (2, 7), (7, 5), (2, 3), (5, 6)] -> PASS
red deletion re-hang pulling the root's component: [(1, 8), (7, 9), (8, 9), (7, 1), (9, 7)] -> PASS
irr former F3: deletion leaving a stale loop when target was a separate entry component: [(10, 4), (6, 4), (4, 6)] -> PASS
irr former F3: stale header after deletion in a multi-source state: [(9, 7), (7, 5), (3, 9), (5, 3)] -> PASS
model boundary corpus: all 16 cases PASS (the reachable-model boundary is gone)
PASS I4: counts vs types                    -> rejected: I4: loopcounts inconsistent with looptypes
PASS I4: records on non-IRREDUCIBLE header  -> rejected: I4: entries on non-IRREDUCIBLE header
PASS I4: IRREDUCIBLE without records        -> rejected: I4: IRREDUCIBLE without entries
PASS I3: empty entry dict retained          -> rejected: I3: empty entry dict retained
PASS I3: empty entry pred set retained      -> rejected: I3: empty entry pred set retained
PASS I3b: entry not a descendant            -> rejected: I3b: entry node not a descendant of header
PASS I3: internal entry predecessor         -> rejected: I3: internal entry pred
PASS I2a: header not an ancestor            -> rejected: I4: body node under non-loop header
PASS I1: header reassigned (oracle catch)   -> oracle comparison diverges
PASS I3 exactness: dropped record pred (oracle catch) -> oracle comparison diverges
negative checks: all corruptions detected
