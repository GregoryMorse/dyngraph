# Fully dynamic breadth-first search in directed graphs

The result maintains a breadth-first spanning tree for a fixed root through
arbitrary finite sequences of single-arc insertions and deletions. The
published order lists exactly the reachable vertices. It satisfies the
three-point BFS condition, orders vertices by shortest distance, and gives
each reachable nonroot vertex a parent along a graph arc from the preceding
level. Initialization takes a duplicate-free enumeration of the full vertex
type and duplicate-free successor rows that agree with the graph.

The model is a word RAM with unit-cost dictionary operations. Work counts
include repeated visits. The volume is one plus the measured parent, child,
cleanup, adjacency, layer, boundary and ancestor-read counts. Space is in
occupied fixed-size records. The two adjacency indexes are included where
specified. The comparison uses `propext`, `Quot.sound`, and
`Classical.choice` as the permitted axioms.

## Statements selected for comparison

The declarations below are in namespace `DynamicBFS`.

| Declaration | Claim |
| --- | --- |
| `step_charge` | Each execution of the metered edit costs at most 4,116 times its volume. |
| `initialized_updates` | From exact successor rows, an arbitrary edit list executes. For initial graph size `n + m₀`, setup and edit charges sum to at most `120(1 + n + m₀)` plus 4,116 times the cumulative volume. At every split of the list, the same execution has a valid certificate and exact queries for that edited graph, with additive time and volume. The reachability query takes two units. The path query takes `6d + 10` units and returns a simple shortest path of distance `d` when reachable, and takes four units and returns no path otherwise. |
| `published_space` | A ready snapshot's certificate uses at most `12n` records in its cover. The full published layout uses at most `16n + 4m` records, where `m` is the snapshot's arc count. |
| `graph_write_space` | The certificate view is unchanged while a metered edit writes the adjacency indexes. The full layout is bounded by `16n + 4m` at the old snapshot, `16n + 4(m + 1)` after the forward and the combined writes, and `16n + 4m′` at the returned snapshot. |
| `initialization_fifo_space` | In the FIFO initializer on exact rows, the discovered-vertex store, child links and active row buffer fit within `9n + 1` extra records throughout the row scans. |
| `deletion_candidate_space` | For an executed tree-edge deletion from a ready state, a cover of the prescan candidate index has at most `m′` occupied keys, with `m′` the returned arc count. |
| `insertion_first_boundary_space` | Either the insertion leaves the certificate unchanged or its first boundary snapshot admits a joint layout bounded by `38n + 4m′ + 1`, including the old and new boundary arrays and the fixed per-vertex slots. |
| `deletion_detachment_space` | The detachment snapshot of an executed tree-edge deletion admits a joint layout bounded by `35n + 6m′ + 1`, including its fixed per-vertex slots. |
| `separate_source_numberings` | A sparse family has `2k + 1` vertices, `2k` arcs and `k` singleton source SCCs for every positive `k`. Choosing any valid BFS numbering separately for the `k` sources gives exactly `k(k + 2)` order entries in total. |
| `virtual_root_domain` | Starting at a new vertex with an arc to every source of that family changes the reachable domain. For two distinct old sources, the second is absent from an order rooted at the first and present in the augmented order. The new root is first. |
| `one_arc_numbering` | For `k ≥ 3`, one additional arc preserves all shortest distances and changes exactly one earliest parent. With the first layer fixed, each allowed order of the new parent blocks has at least `k − 1` positions whose vertex differs from the original numbering. |

The initialized-history statement uses the indexed initializer, metered edit
and actual query functions realized in `Solution.lean`. The repair statements
select specific points of that same algorithm. The full mathematical
development in `proof/` also checks intermediate phases and additional
structural claims. The mathematical and interface receipts record those
scopes separately. This snapshot carries the MIT licence for the Lean code.
