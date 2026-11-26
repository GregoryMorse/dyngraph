# Fully dynamic lexicographic breadth-first search in directed graphs

Given a fixed root, the graph's forward arcs refine a queue of ordered
cells. A legal next vertex lies in the first cell and is the root or has
an already selected predecessor. The recorded tree stores the refinements
and selections needed to recover a prefix cut. Insertions, deletions and
vertex registration act on the supplied registered universe.

The initialized results concern a release-aware word-RAM execution on
represented graph and adjacency rows. The hypotheses include a registered
root, support of the graph in the initial universe, duplicate-free
vertices, sufficient word width and the stated label and row conditions.
The expected bounds average over a single uniform seed retained through
the fixed input edit sequence. Space counts occupied dictionary words,
tree-node words and live scratch in the same execution. The comparison
uses `propext`, `Quot.sound`, and `Classical.choice` as the permitted axioms.

## Statements selected for comparison

The declarations below are in namespace `DynamicLexSearch`.

| Declaration | Claim |
| --- | --- |
| `replay_iff_four_point` | For a duplicate-free, closed registered universe containing the root, consider a duplicate-free order starting there and listing exactly its reachable vertices. Such an order has a valid ordered-cell replay if and only if it satisfies the directed four-point condition. |
| `directed_instability` | For every `n ≥ 5`, valid orders exist both on a directed path with `n` vertices rooted at zero and after inserting the arc from vertex 1 to vertex `n − 1`. Any pair of valid orders has at least `n − 3` differing positions in each direction. |
| `materialized_writes` | On that family, any sequence of direct index writes that turns one materialized order array into the other uses at least `n − 3` writes. The same lower bound holds for the reverse edit. |
| `initialized_updates` | For every admissible input and fixed sequence of edits, the stored execution returns a valid rooted replay on the final graph and universe. The per-edit expected time is bounded by a constant times its work measure and also by a constant times its resulting graph size. The total expected time is linear in the initial graph size plus the sum of the edit measures and one. Its initialization and edit observations admit a simultaneous occupied-space bound of `2²⁰(n + m + 1)` words, measured on the initial graph and the respective updated graphs. |

Registration and inert arc calls have work measure one. For an active arc
call the measure uses the vertices outside the retained prefix in the
updated universe. It adds their count and the sums of their incoming and
outgoing degrees in the edited graph. The space statement conservatively
allows every combination of observed dictionary, tree and scratch
occupancies for the corresponding execution and seed.

`Solution.lean` connects the statement to the stored executor and its
time and space traces. The complete mathematical replay in `proof/`
also includes the event, correction, fringe, certificate and other
supporting claims. The mathematical and interface receipts record
those scopes separately. This snapshot carries the MIT licence for the
Lean code.
