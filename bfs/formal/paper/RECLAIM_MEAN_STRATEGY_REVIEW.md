# Reclamation/collapse review after six submissions

The first six attempts are terminal failures, not accepted evidence. Their
input, manifest and failure hashes are pinned in
[the review](RECLAIM_MEAN_STRATEGY_REVIEW.json). All seventeen original
theorem statements and algorithm/structure declarations remain byte-identical
to [the first freeze](RECLAIM_MEAN_FROZEN.json).

The sixth run compiled the new base module and all old dependencies. The
recursion proof reached its final arithmetic. Its right-subtree bound used
the local `lstate` alias while the goal used the expanded left-call result;
the arithmetic procedure treated these as unrelated atoms. The other
remaining diagnostic is an unused precision parameter in a source-only
helper. The dependent collapse module has not yet compiled and is not credited.

The initial approach applied local rewrites as individual elaboration errors
appeared. The replacement strategy normalizes the source state, match binders
and cost projections before comparison and arithmetic. It reviews the whole
three-module chain, including restoration/collapse, rather than presenting
base compilation as full acceptance. The frozen public helper parameter is
retained by proof case analysis, without changing a statement or runtime
procedure. [The strategy source snapshot](RECLAIM_MEAN_STRATEGY_SOURCES.json)
pins the starting repairs and is checked against the first freeze.

The attempt counter continues at seven; it is not reset. At most six
submissions use this revised approach (7–12), after which another substantive
review would be required. The unchanged request-v2 driver, complete original
targets, exact types, allowed axioms and fresh imported-kernel replay remain
mandatory. Local guards and the .111 aggregate 8 GB/no-swap cap are unchanged.
No resource-limit failure, proof placeholder or statement weakening is waived.
