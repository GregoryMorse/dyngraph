# Initialized growing clients and graph interface

This card supplies S01.model / S03.cost / S03.maintenance dependencies of
`LEX:thm:complexity`, `LEX:thm:correct`, `LEX:extra:registration`,
`LEX:extra:mixed_sequences`, `LEX:lem:noop` and the indexed maintenance claims.
Its exact acceptance is recorded in `current_evidence.json`. The six existing
whole-claim closures are unchanged; client counts do not close expected time.

## Same automatic initializer

`PaperInitialSearch` executes root-isolating seeding, the actual first-root
step and the automatic `LeafCompletion.finish` continuation. It supplies no
order to the search. `PaperInitialIndex` constructs linked order, positions,
rank array and registered count from that result, paying actual count passes.
`PaperInitialTree` creates the root metadata and scans the computed order's
outgoing rows with the checked closed reparenting program. `PaperInitialization`
adds the actual boundary stack, root lookup, right-child descent and local cache
normalization. Every stage has exact output refinement to the original
initializer and a universal operation normalization before its selected
correctness/cost theorem is used.

`PaperInitialization.correct_client_bound` derives the full initial cached
graph model with at most `4398046511104*initialWork` word/request units, where
`initialWork = 1+|V|+sum(outdegree,V)+sum(indegree,V)`. These constants are loose
normalization allowances, not measured latency or optimal constants.

## Registration and every dispatch arm

`PaperRegistrationProgram` costs the actual member splice, conditional outer
splice, root-only certificate fork or cached-cell append, cell/done indices,
registered count and fixed-depth graph installation. The enlarged-universe
model is derived from the old model and isolation. `grow` uses at most 8192
client units, `ensure` at most 16384, and two-endpoint `prepare` at most 65536.
The membership guard executes the actual stored leaf-location lookup.

`PaperEntryProgram` pays the arc-status and position probes, including an
allowance for the nested concrete arc lookup. Inert dispatch has constant
client work. Its other arm is exactly `PaperActiveCache.update`, with no
ghost-order traversal. The old order and actual stored position derive the
retained prefix and suffix budget. `PaperAllEntry.arc_refines` identifies the
complete returned state with the existing growing-history `arcStep`.

The analytic entry budget is 1 on an inert arm. On an active arm it is
`1+s+D_out,new+D_in,new`, with the remaining set computed mathematically from
the old order and the actual pivot position. Endpoint preparation adds one
constant budget unit. These are proof measures; the executable guard does not
enumerate a universe, compute this budget or receive a suffix/deletion order.

## Indexed graph data, edits and cursors

`PaperGraphIndex` stores outgoing and incoming rows in two indexed circular
families. `editRow_correct` proves insertion/deletion, including already-present
and already-absent cases. `edit_correct_bound` derives both new adjacency
relations from the old graph model and changes only the two endpoint rows,
with at most 4096 client units. No arbitrary graph-copy callback is charged
one unit. `contains_correct_bound` realizes the semantic arc-status query.

The computational model treats an adjacency row as a shared read-only cursor:
an indexed head lookup followed by direct next/payload word fields at numeric
node addresses. `PaperGraphRead.cursor_primitives` gives those literal bounded
operations. `handles_correct` derives exact circular termination from the old
stored row/count invariant. `row_correct_bound` proves the complete enumerated
neighbor list and degree-linear traversal volume. `row_inputs` and
`edited_inputs` derive the successor/predecessor membership and uniqueness
laws for the actual stored graph. The functions in the functional client
signatures denote these shared row views, not host closures, whole-map copies
or repeated materialization of all adjacency rows. Each client loop pays for
its actually visited neighbors; graph-row interpretation does not supply a
free scan-multiplicity or total-cost contract.

`PaperAllEntry.graph_arc_correct_client` composes the actual two-row edit and
the endpoint/dispatch client into one returned graph/LexBFS result, deriving
both new models and a complete entry client bound. The adjacency data laws
identify the current input graph data; they do not supply a desired new
certificate, tree, cache, cost or terminating execution.

## Finite initialized executions

`PaperAllEntry.Run` records actual computed step results and sums their client
volumes and analytic step budgets. Its ghost representation annotations are
discharged by `run_exists` from valid input data and the old model. The caller
does not supply a run or any next model. `step_independent_order` proves the
ghost order witness cannot select a different metered program. `run_sound_cost`
derives the final model and the summed bound, and `run_length_le_work` derives
the number-of-actions allowance from the actual budgets.

`PaperGraphIndex.actions_correct_bound` executes the graph edits on the same
action stream with at most `8192*actions.length+64` client units. Finally,
`PaperAllEntry.initialized_joint_run` starts from the actual automatic
initializer and any valid represented input graph, derives an actual finite
client execution and both final graph/LexBFS models, and includes the actual
graph edit volume in the total bound
`2305843009213693952*(initialWork+sum(stepBudgets)+1)`.

## Remaining exact boundaries

The count distinguishes scalar/control/record/array words from plain indexed
dictionary requests. It is not dictionary internal time. S04 must justify the
standard dictionary probability/cost law with its seed/client, conditioning
and per-call versus amortized quantifiers, then lift this same execution and
the complete static verifier. Global finite-history word/address ranges and
simultaneous modeled space also remain open, including inactive records and
monotone logical allocation counters. Live certificate size alone is not a
proof of these bounds. No Python syntax/interpreter, ABI/compiler, packaging
or host allocation verification is required. Corrected component accounting,
ordinary BFS S05-S07 and final S08 reconciliation keep their existing exits.
