# Registered update frontend

This card advances `S02.correct` and `S02.termination` for `LEX:lem:noop`,
`LEX:thm:correct` and `LEX:extra:mixed_sequences` on registered vertex sets.
[FRONTEND_CARD.json](FRONTEND_CARD.json) records the checked target, remaining
exits and six-attempt budget. Attempt 05 passed the source-bound type, axiom and
imported-kernel audit. Endpoint registration remains a separate required exit.

`PaperFrontend.dispatch` tests the old arc value and cached positions. It
returns the unchanged stored state when the requested arc value already holds,
the tail is not selected, or the head's selected position is at most the tail's.
This includes self-loops and backward arcs. Otherwise it calls exactly the
existing stored `CircularRawUpdate.update`; its support witness comes from the
old joint invariant. The old order is a proof index and is never scanned by
this frontend.

`PaperRegisteredSequence` records actual dispatcher calls and constructs a
complete finite execution for any valid insertion/deletion stream, starting
from the computed initializer. Stream input laws describe registered endpoints
and the edited adjacency lists; they contain no next-state invariant or
termination field. Closure of the edited graph is derived from old closure
and registered endpoints. Each successive stored invariant is derived by
`dispatch_preserves`. The separate `dispatch_independent_order` theorem makes
the result independent of the choice of ghost order/proof index. `run_unique`
proves uniqueness and `run_sound` proves correctness of every recorded
execution, in addition to `run_exists` constructing one. This does not select
a lucky execution witness.

The proof does not stop at reachability. `PaperReplayAgreement.Ahead` states
agreement on all targets still live after each prescribed pop. The proof
derives exact event-tree equality, valid replay, rooted reachable-set coverage,
the same first parents and the same shortest distances. `PaperInertState`
then transports the complete maintained model: certificate/order indices,
circular child tree, parent/level fields and boundaries. The frontend
derives `Ahead` from its cached tests; the caller supplies only the old invariant
and valid graph/update input laws.

The guard uses fixed first-order Boolean/option/rank branches. Its conservative
scalar allowances are 12 words for an unchanged arc, 20 for an absent tail,
28 for an absent head and 32 when both positions are present. A further 32 words
cover caller setup, extracting the position-map handle and the arc-query
adapter. These allowances include tests, moves, branch/return control and rank
comparison. They exclude ADT-internal work. There is one arc-status query and
at most two position queries; the graph edit itself is a separate model
operation. Cached positive ranks are derived at most `|V|` from the old
invariant, so their finite-word interpretation follows from the explicit word
room used by the model.

Scalar/query counters are logical observations, not runtime fields. Dictionary
expected time, all remaining operation costs and covered simultaneous space
remain open. This is mathematical pseudocode verification; Python, an ABI,
compiler behavior and concrete allocation are outside the task.

The accepted audit covers 299 source-bound modules and 1,564 theorem statements,
including 39 new declarations for this card. Twelve paper modules were compiled
in this attempt. The other 287 dependencies were reused from the fully fresh
rank-03 audit, with source and all three object hashes checked. Fresh imported
kernel replay includes the new modules and generated type/axiom audit roots.
This is supporting evidence for S02; growing-universe registration, the full
cost theorem and the final whole-paper gate remain open.
