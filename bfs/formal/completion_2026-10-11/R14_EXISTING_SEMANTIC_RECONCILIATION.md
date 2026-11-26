# Reconciliation of three already checked mathematical results

This review introduces no Lean declarations and claims no new proof run.
It uses the immutable 6103 fresh-source audit, pinned by R01's
`baseline_audit_receipts.json`, on Lean 4.35.0-rc3, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`. Closure additionally requires
independent checks of the current transitive source closure, archived source
bytes, exact statement/type records, allowed axioms, and imported-kernel
coverage. A name appearing in an inventory alone is insufficient.

## Transposability: `prop:transp`

The paper defines transposability relative to a fixed valid order. In
`TranspositionValidity`, `Vertex = Fin 4`, with `(r,a,b,c) = (0,1,2,3)`.
`graph_edges` gives exactly the three arcs from the root and the symmetric
pair between 1 and 2. `exchange` swaps vertex labels in the fixed
duplicate-free order `[0,1,2,3]`; this is exactly exchanging their positions.

`rooted_witness` proves validity of the original order and the two valid
exchanges `[0,2,1,3]`, `[0,3,2,1]`, and invalidity of `[0,1,3,2]`.
`rooted_of_valid` includes root-first, no repetitions, exact reachability,
and actual recorded front/refinement execution. All four vertices are
reachable. These are complete graph executions, rather than just tests of
the four-point predicate. `transposable_witness` supplies both orientations
of the first exchange. `not_equivalence` proves the first assertion.
`no_classification`, for every type of cell identifiers, excludes any
vertex-to-cell assignment whose equality relation coincides with this
transposability relation. This proves the flat-partition consequence.

The conclusion concerns freely exchangeable classes in this fixed order.
It is not a lower bound against arbitrary partition-based algorithms.

## Storage separation: `prop:sep`

In `SeparationGraphs`, `V = [0,1,2,3]` again identifies `(r,a,b,c)`.
`first` and `second` are exactly the two arc sets in the manuscript.
`firstAfter` and `secondAfter` both delete the same original arc `(0,2)`.
`deletion_applicable` proves that this arc exists in both old graphs.

`built_rooted` gives actual complete rooted executions. `old_orders`
identifies their shared order as `[0,1,2,3]`. `actual_slice_projections`
proves that each computed projection represents the actual selection-time
slices. `ProjectionCost.Represents` includes the root interval, slice
membership, ordered children, and immediate containment; it is not merely
an equality between two arbitrary forest values. `same_projection` proves
the computed projections equal. `different_certificate` excludes even
`History.Equiv`, which already allows permutations within leaf payloads.
Thus the recorded event trees differ, independently of leaf-list order.

`separation_witness` combines the equal summaries, unequal certificates,
applicable deletion, and post-deletion reachability distinction. Its walk
clauses and lower bounds establish shortest distances 1 before and 2 after
the deletion in the first graph. Vertex 2 is unreachable in the second.
`updated_orders_iff` identifies both valid post-deletion orders of the first
graph. `all_post_orders_differ` quantifies over every valid post-deletion
order on both graphs, so the distinction does not depend on a tie choice.

This is the stated storage separation. It proves no impossibility of
recovering the discarded information by rereading the graph.

## Universal sparse instability: `thm:instability`

`Instability.path n` is exactly `0 -> 1 -> ... -> n-1`, rooted at 0, on
`List.range n`; `shortcut n` inserts exactly `(1,n-1)`. The vertex list has
length n and no repetitions. `path_edges_exact` and `shortcut_edges_exact`
identify the edge lists with the graph relations. `sparse_family` proves
these lists duplicate-free, with exactly n-1 and n edges. These exact
counts imply the manuscript's linear edge counts for every n at least 5.
`single_arc` proves the inserted arc was absent and all other arcs agree.

`general_instability` assumes only `5 <= n`. It first proves existence of
a complete valid rooted order for each graph. It then quantifies over
every pair of such orders and concludes the n-3 Hamming bound in both
directions. `hamming` counts unequal entries at the same indices, using
`Relabel.position = List.getD`; the two orders have equal length n, so the
default value outside a list is never used in this comparison.
`path_unique_order` and `shortcut_no_late_fixed_point` establish the
manuscript's proof: every index from 3 through n-1 moves. There is no
deterministic tie policy or preselected output assumption.

This closes the output-distance theorem. The separate in-place write
corollary and its exposed-map interface require their own reconciliation.
No general dynamic runtime lower bound follows from this review.

## Exclusions

These three closures do not verify the efficient update, expected hashing
time, physical memory model, simultaneous RAM, Python implementation,
ordinary BFS loops, experiments, or either whole paper. They add zero to
the declaration/module inventory. All manuscript and proof source bytes
remain unchanged. Final full-source CI and the public artifact remain open.
