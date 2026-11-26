# Initialized growing histories on the original vertex labels

This card addresses S02.correct and S02.termination, with literal claim anchors
`LEX:thm:correct` and `LEX:extra:mixed_sequences`. It composes the previously
checked graph, registration, initialization and active-cache procedures.
[The card](GROWING_HISTORY_CARD.json) states the target and audit budget.

The graph input is finite: every true arc has both endpoints in the tracked
vertex list. `PaperGraphSupport.Support` expresses that usual graph
well-formedness condition. It derives closure and proves that a fresh label has
no incoming or outgoing arc. Fresh isolation is not a supplied postcondition.

`PaperEndpointRegistration.tracked` uses the actual owner/cell/done leaf lookup.
Its result is proved equivalent to tracked-universe membership from the stored
certificate representation and replay. `ensure` either retains the state or
calls the checked cached registration. Insertions prepare both endpoints,
including equal endpoints; deletions do not register absent labels. The
prepared vertex list is a ghost specification, not the runtime membership test.

`PaperCachedFrontend` retains the actual state/cache for inert edits. Its
active procedure is definitionally equal to `PaperCachedRepair.update`,
including the same stored graph update, parent ascent, right descent and
normalization. A changed deletion arc must have tracked endpoints by graph
support. Thus deletion with an absent endpoint is handled by the inert branch.

`PaperGrowingSequence.step` composes preparation and dispatch. Its ghost order
and universe witnesses do not change the computed result; both independence
equalities are proved. Actions include standalone registration, insertion and
deletion. Adjacency input laws assert only exact successor/predecessor data for
the edited graph and duplicate-free successor rows. They supply no desired
next-state invariant, chosen output order, fringe, cache or terminating run.

`run_exists` constructs an actual execution from an old maintained state.
`run_unique` proves independence of proof/order witnesses. `run_sound` proves
every actual execution correct under the graph input laws. `initialized_run`
starts at the actual computed cached initializer and derives existence,
uniqueness and the final joint model for arbitrary finite actions.
`initialized_correct` gives the final model for every such initialized run.

The joint model maps to the manuscript correctness clauses as follows. All
these properties are derived for the same final stored state.

| Paper conclusion | Checked final-model content |
| --- | --- |
| Replay-valid order, exactly the reachable set | `RootedOrder` in the order core: front-valid replay, duplicate freedom and graph-reachability equivalence |
| Event-for-event maintained certificate | Actual certificate heap representation, exact footprint and history `Equiv` to fresh replay; event identities/times/children agree and leaf-member order is free |
| Static parent tree and levels | Circular tree representation and `AuxCore.Model`: stored parent is `ParentState.first`, stored levels realize graph shortest distances, and absent vertices have cleared fields |
| Static level boundaries | `BoundaryArray.Model` for `BoundaryTrace.build` from the actual levels and selected order |
| Maintained registration cache | The actual initialized/registered/repaired cache invariant in `PaperStoredRegistration.Model` |

Vertex labels remain in the original type throughout; there is no unproved
backend law or output refinement contract in the initialized statement.
The finite graph, root and initial-list uniqueness are input conditions;
successive universe uniqueness, graph support, cache and all stored invariants
are conclusions. Runs are finite actual-step executions, not an assumed next
invariant at each recursive call.

The selected local registration allowances do not establish expected constant
registration time. Full standard-model operation accounting, dictionary
expectation, simultaneous modeled workspace and the separate mathematical
verifier/projection/component interfaces remain open. This development proves
no Python syntax/interpreter, ABI/compiler or concrete allocation behavior.
