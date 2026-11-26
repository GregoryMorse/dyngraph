# Dynamic LexBFS prototype contract

This specification describes the Python update and certificate interfaces.
The companion Lean packages verify the corrected manuscripts' mathematical
pseudocode, including correctness, termination, expected work and space in
the stated models. The Python prototype and its timing records are empirical
supplements.

## Input and maintained state

The input is a directed graph with a fixed root and consistent successor
and predecessor sets. Loops are allowed but ignored by the search. Only
root-reachable vertices occur in the exposed order. The certificate also
represents the unvisited residue. Isolated new vertices can be registered;
new endpoints are registered before the arc update is processed.

The state contains an order and inverse position map (positions start at 1),
BFS parents and levels, level boundaries, and a pivot-tree certificate.
Each reachable nonroot vertex's parent is its first predecessor in the
maintained order. The root's stored tree level uses graph.Tree's convention;
graph distances equal levels minus the root's level.

## Validity and ties

The replay starts with the root isolated in front of the remaining vertices.
Choose a vertex from the first live cell, remove it, then refine remaining
cells by its successors, placing hits before misses. Stop at the unreachable
residue. The certificate records pop/rest, hit/miss (including hit-all,
singleton and empty-miss events), and the initial root split.

The maintainer preserves a valid order, not a uniquely specified order.
Cells are seeded in old-order order; refinement appends hits in successor
iteration order; selection takes the front cell's head. This is not stable
tie-breaking against the old order and is not an implementation of LBFS+.
Equal-label vertices in one live partition cell may be permuted at that
moment. Co-cell relations taken at different moments need not be transitive;
this does not rule out partition-refinement algorithms.

## Update API

build_certificate(root, succ, pred, order=None) creates a consistent state.
When an order is supplied, it checks that order by replay and records that
execution. The public do_inc_add_edge and do_dec_remove_edge entry points
dispatch to the certificate update when a certificate is supplied. Callers
must mutate BOTH adjacency maps first and then call the appropriate update
routine. See the correctness suites for complete examples.

For dynamic use, pass both maps during initialization. The builder converts
their rows to LinkedAdjacency in place, preserving each row's iteration order.
Create rows for new vertices with LinkedAdjacency(), as the insertion helper
does. Replacing a row with a native set can invalidate the degree-sensitive
iteration cost after deletions.

For a non-inert update (x,y), the replay through selection of x is unchanged;
the changed decision occurs in x's refinement. Inert cases are loops,
unreachable x, and a reachable y preceding x. They leave the reachable state
and event history unchanged, apart from any necessary endpoint registration.

## Representation and cost

BFSTree subclasses graph.Tree, using graph.DLinkedList for ordered children
and a dictionary from child vertex to list node. Membership and removal do
not scan children. The virtual root's full child list and actual root-edge
list remain distinct, as required by graph.Tree. Dynamic calls defer subtree
depth propagation and assign levels during replay. Both rebuild baselines
use this same representation. Child rank access is supported only at [0]
and [-1]; arbitrary rank queries are outside this interface.

Successor and predecessor rows also use a doubly linked sequence and a
vertex-to-node dictionary. Neighbor iteration follows live links, rather
than scanning a hash table whose capacity can reflect earlier degrees.
LinkedAdjacency provides set membership and idempotent add/discard operations;
removed nodes have both links cleared. Both static baselines use these rows.

In the paper's RAM model with expected constant-time dictionary operations,
the non-inert bound is O(s + sum_{v in U_T} deg_in+out(v)) for registered
endpoints. Here T is x's old position, U_T contains every vertex unpopped at
T (the old reachable suffix AND the unreachable residue), and s = |U_T|.
The residue is enumerated even if it stays unreachable; this cost must not
be omitted from the suffix term. New-vertex registration may add O(n) after
the never-hit-chain cache is invalidated. A block of k registrations starting
with an invalid cache costs O(n+k). Inert updates on registered vertices
cost expected O(1); an inert update registering a vertex costs O(1+rho).
Every update has expected O(n+m) algorithmic cost under those assumptions.
This matches static recomputation in the general worst case; the benefit is
the constant-time inert case and the suffix-sensitive bound on other updates.

These are operation bounds, not worst-case CPython latency guarantees.
Python dictionaries resize and cyclic garbage collection may cause pauses.
The benchmark reports core time and explicit-reclamation-inclusive time.
W is a selected-operation proxy, not a count of all work or a speedup bound.
P counts changed positions on the union of old/new reachable sets, using
an absent sentinel; E is the event-fingerprint symmetric difference.

## Verification

In the extracted code supplement, `python -B bfs/replay_public_supplement.py`
checks source and data hashes, runs the tree, adjacency and insertion
regressions, reruns the boundary comparison, and regenerates the five tables
from frozen timings. See [the supplement guide](README_CURRENT_SUPPLEMENT.md)
for commands and coverage.

The full checkpointed campaign uses integer vertex labels and starts each
branch from the static builder. It checks all 20,971,520 labelled loopless
single-arc updates at n=5 and all 589,824 ordered pairs at n=4. The boundary
comparison covers every valid initial order on all loopless graphs at
n=2..4, including 94,184 updates and 45,156 comparisons of non-inert
correction with an independent prefix replay. Validation checks reachability,
order, parent, level and equality with a fresh certificate on the returned
order.

The tree regression forbids child iteration during updates on two sparse
families and counts the indexed child operations. The path with a shortcut
forces large order changes for n>=5. The write lower bound in the paper
applies to one in-place position map. The decremental O(nm) total-time
bound remains a conjecture.
