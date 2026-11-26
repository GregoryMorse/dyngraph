# Computed cache initialization and isolated registration blocks

This card advances S02.correct/S02.termination and S03.maintenance for
`LEX:extra:cache`, `LEX:extra:registration`, `LEX:thm:correct` and
`LEX:extra:mixed_sequences`. See [CACHE_INITIALIZATION_CARD.json](CACHE_INITIALIZATION_CARD.json).

The constructor operates on the actual initialized graph state. It reads the
root's completed-leaf map entry and that node's parent. Root-first replay
proves that this node is either the entire singleton-root certificate, or the
completed left child of the initial root split, so those two indexed reads
locate the actual certificate root. No assumed root address or root search is
an input.

`PaperCacheWalk.descend` follows actual stored right-child fields with
`registered+3` fuel. Valid replay derives passivity of the final miss cell:
it contains neither the root nor a vertex hit by a popped predecessor. A
legal pivot cannot be there. Popping therefore leaves this path unchanged,
and a refinement adds at most one event to it. This derives right-spine height
at most `|V|+2`, and the stored walk's exact node-read count equals that height.
The supplied fuel cannot run out. The root lookup's two requests and later
normalization are separate from the reported `rightReads` count.

The underlying old model permits an empty certificate cell tagged with reserved
outer-list handle zero. `PaperCacheNormalize` derives that such a cell is empty
from the actual linked-list invariant. It uses the existing verified local
collapse on that one leaf to give it the fresh positive `nextSlot` handle.
Members, live-cell order and the canonical event history are unchanged. Its
constant charge follows from the existing collapse bound instantiated on a
one-node subtree. This discharges positivity; it is not a new constructor
precondition. A positive end cell or singleton done root is retained directly.

`PaperCachedInitialize.create` composes this constructor with the same checked
graph initializer. Its target statement derives the entire graph and cache
model with no cache, path-height or end-slot hypothesis. Selected initialization
charge is bounded by `1024*initialWork`; right-child reads are at most `|V|+2`.
The actual recursive `registrations` procedure then composes isolated fresh
vertices, with selected charge at most `71*k+1`. Freshness/isolated-row laws are
graph input conditions; successive graph closure and cache invariants are
derived. `initialized_registrations` has no external cache hypothesis.

These counts do not close full RAM normalization, dictionary expected time or
simultaneous modeled space. The later [active cache repair](CACHE_REPAIR_MODEL.md)
now supplies the actual saved-ancestor/post-resume proof with suffix-event
charges. The later [growing-history proof](GROWING_HISTORY_MODEL.md) supplies
the initialized arbitrary-action composition. No root scan,
desired cache, total-cost bound or guessed walk multiplicity replaces those
obligations. Python, interpreter
behavior, ABI/compiler output and concrete runtime allocation are outside scope.

Accepted cache-initialization attempt 03 covers 307 source-bound modules and
1,623 theorem statements, including 21 new declarations. Twenty paper modules
were freshly compiled; 287 unchanged dependencies were reused from the fully
fresh rank-03 audit after source and all three object hashes were checked.
Fresh imported-kernel replay includes all sources and generated audit roots.
This constructor receipt is unchanged; the later repair has its own fresh
source-bound receipt. The later growing-history composition also has its own
fresh receipt; this constructor receipt is not relabelled as covering it.
