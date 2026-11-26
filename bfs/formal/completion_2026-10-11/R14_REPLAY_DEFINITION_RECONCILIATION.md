# Exact replay theorem: definition reconciliation

This review targets `bfs_paper/dynlexbfs.tex:466–476`, including the
reachable-front stopping convention used in its proof. It grants no proof
credit before the complete source/type/axiom/imported-kernel audit passes.

| Manuscript object or condition | Formal object and reason |
|---|---|
| Finite directed graph on V, with root r | `E : α → α → Bool`, `V.Nodup`, `r ∈ V`, `Completion.Closed E V`. A list enumerates the finite vertex set; closure rules out arcs from V to objects outside the graph. No symmetry, acyclicity, or loop-free condition is added. |
| Order on exactly the reachable set R | `order.Nodup` and `∀ w, Completion.Reachable E r w ↔ w ∈ order`. Reachability is inductive reachability in the original E, not in a substituted graph. |
| σ(r)=1 | `order.head? = some r`. Formal positions start at zero. Adding one to every position preserves all strict comparisons in the four-point condition. |
| Root singleton followed by V minus root | `Size.initial r V`. The converse starts on this same full V; it does not replace V by the reachable set. Unreachable vertices remain in the residue. |
| Actual recorded front selections and hit-first refinement | `Execution.Valid E r [] 1 order (Size.initial r V)` in `Completion.RootedOrder`. `History.step` and the ready/partition invariant connect those steps to chronological labels. |
| Reached front vertex at every step | `Execution.Reached`. `ReplayReachableLabels.labels_valid` derives this using a path crossing from the visited prefix; it is not assumed as a property of the future output. Unreachable vertices have no incoming arc from any popped vertex, so their labels are zero. |
| Four-point rule on original vertices | `ReplayFourPoint.FourPointOnOrder`: c<b<a<order.length, E(c,a)=true, E(c,b)=false imply an earlier d with E(d,b)=true and E(d,a)=false, using `Relabel.position` only to select the original vertices. `Relabel.graph_edge` removes the indexed graph guard within these bounds. |
| Stop after precisely R | `ReplayFourPoint.rooted_terminal` proves `Completion.Terminal E r order (History.run E 1 order (Size.initial r V))`. Any further front choice lies outside order; a reached choice would be reachable and therefore in order, a contradiction. |
| Both directions, including actual final stop | `ReplayFourPoint.paper_replay_terminal_characterization`, under exactly the graph/root/order assumptions above. The unstrengthened `paper_replay_characterization` concludes the same equivalence with `RootedOrder` alone. |

The earlier `Relabel.rooted_order_characterization` supplied only the forward
transport from a generic recorded order. The earlier `RootedLabels` converse
initialized on `order` itself. The new bridge removes that mismatch and
retains arbitrary unreachable residue in V.

The conclusion is a semantic equivalence for the paper's static replay
theorem. It supplies no efficient-update composition, primitive cost,
expected hashing time, allocation/space theorem, Python refinement, ordinary
BFS repair-loop theorem, or whole-paper verification claim. Its component
counts overlap existing dependencies and must not be added to the registered
global inventory without separate inventory reconciliation.
