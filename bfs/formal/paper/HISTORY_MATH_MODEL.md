# Same stored API, cache and initialized finite histories

Necessary S02.correct/S02.termination/S03.cost and S03.maintenance dependency
of `LEX:thm:correct`, `LEX:thm:complexity`, `LEX:extra:cache`,
`LEX:extra:registration`, `LEX:extra:mixed_sequences` and `LEX:lem:noop`.
Exact acceptance: `HISTORY_MATH_ACCEPTED.json`; frozen mathematical targets:
`HISTORY_MATH_FROZEN.json`. This is costed mathematical pseudocode under the
existing standard ADT model, not host-language execution verification.

## Actual pipeline

`PaperCachedStored.active` executes `PaperActiveStored.update` between the
accepted parent ascent and returned-heap right descent/normalization. Both
graph indices and the complete graph/BFS state come from that SAME execution.
`active_eq` identifies its stored result with the original correct cached
procedure; `correct_bound` derives the new graph and cached joint model and
the complete active scalar-word/plain-request bound. No new cache or traversal
bound is a caller input.

`PaperGrowingStored.Action` has only registration and arc-edit arguments:
`register v` and `arc ins x y`. There are no external successor/predecessor
functions. `arc` prepares insertion endpoints, reads the actual old stored arc,
executes the actual cached guard and either performs the inert graph edit or
calls the checked cached active procedure. Edited adjacency is constructed
internally and its laws follow from the graph representation. Equal endpoints,
absent-endpoint deletion, new labels and repeated registration are included.

`arc_same` identifies the full returned graph/BFS pair with the original
all-entry semantics instantiated by those actual stored rows. `arc_correct_bound`
and `step_correct_bound` derive graph support, universe uniqueness, root
membership and the full joint model after every action, with complete client
volume in the existing per-step suffix/degree budget. Ghost order witnesses
do not select a different runtime result; `step_independent_order` proves it.

`PaperStoredHistory.Run` threads these actual calls. `run_exists` constructs
an execution for EVERY finite action list from the old maintained model;
no adjacency-input stream or desired next invariant is supplied. `run_unique`
proves the returned state unique despite proof/order witnesses.
`run_sound_cost` derives the final graph/BFS/cache model and summed client
volume for every execution. `initialized_run` starts from the actual computed
initializer and derives execution existence and the final joint model.

The model has the same meaning as the checked mapping in
`GROWING_HISTORY_MODEL.md`: replay-valid order covering precisely the reachable
set; certificate history equivalent event-for-event to fresh replay; exact
parent tree and shortest levels, with absent fields cleared; exact level
boundaries; and the maintained registration cache. The added graph component
represents the actual edited graph. Input graph support, root membership and
initial universe uniqueness are ordinary finite-graph input conditions.

## Counts, termination and limits

The complete step volume is at most `4611686018427387904 * stepBudget`.
Initialization plus a finite execution is at most
`18446744073709551616 * (initialWork + summedStepBudgets + 1)`.
An active budget uses the actual edited outgoing/incoming degree mass and the
old indexed cut; inert and registration work is constant per call. Budgets,
orders and accumulated counters are ghost analysis, not runtime prefix scans,
history logs or allocations. The algorithm does not call `stepBudget`.

Finite-list induction constructs executions and derives every next invariant.
Individual clients are total and use the existing representation-derived
cursor/fuel and complete-output results. No terminating execution is assumed
by `initialized_run`. Its `Run` witness is an output of the theorem.

These are scalar-word/plain-request operation counts under the stated standard
primitive laws. They do NOT instantiate the full pipeline in the concrete
dictionary request semantics. The existing `PaperRequestMean` theorem still
needs a SAME-execution semantic-request/state interpretation and its numeric
domains. Counting requests alone is not an expected-cost proof. D2/D3's exact
per-update/history expectations remain open; no desired algorithm-cost law is
an assumption here. D4 global word/address ranges and simultaneous modeled
space/reclamation, corrected components, ordinary BFS and S08 also remain.

## Evidence and required spelling repair

The minimal closure has 433 modules / 2,301 theorem declarations, including
12 new results. The unchanged request-v2 driver checks source/object/kernel
hashes for reused wordclients 06 dependencies, compiles the new/imported
mathematical modules and exact audit roots, and performs fresh imported-kernel
replay. Earlier receipts and seven whole-claim closures retain their scope.

Four bounded submissions were used. The first two fixed normalization and
projection proofs in the dispatcher; the third reached the history module.
The name `initialize` is a Lean command keyword and required `«initialize»`
in its declaration and theorem reference. The exact two spelling changes are
pinned to the failed input/log in `HISTORY_MATH_IDENTIFIER_REPAIR.json`.
`HISTORY_MATH_REPAIR_CHECKS.json` rejects changes to initializer cost, history
bound and hypotheses. Mathematical bodies and statements are preserved;
first-draft text bytes differ only by the mandatory quotes. The original
failed source remains recoverable. The fourth submission passed exact
types/allowed axioms/fresh kernel replay. No linter or theorem was weakened.
