# Graph dictionary receivers and stored-set histories

## Source and proof boundary

The current unchanged `graph.py` hash is
`d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`.
The reviewed caller is `verification_algo_test` and its corresponding timing
framework, not a nonexistent generic CFG implementation.

`graph.py:1159` creates pred before succ for the root. Endpoint registration at
1164–1173 tests succ presence and creates succ before pred. Edge insertion at
1175 calls `succ[a].add(b)` before `pred[b].add(a)`. Rejection at 1184 and deletion
at 1208 call `remove` in the same order. Removal callbacks at 1210 precede the
isolated-node pruning at 1211–1216. The batch dictionary/set copies are separate
paths. `succ_to_pred` at 398–403 is another constructor still to be refined.

The pinned CPython release remains commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`.
The immutable primary [set source](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
was reread this turn. This version's add scans skip dummy slots, insert at the
virgin terminal, increment both fill and used, and then test the resize guard.
No dummy-reuse branch from a different version is substituted.

The new proofs use ordinary successful fresh set-object allocation identities,
dictionary reference semantics, stable decoded key values and the preceding
stored-field/array/primitive allocator-response kernel. These are permitted
physical/API inputs. They do not establish native object/table/block ownership,
ABI layout, installed vendor source/binary correspondence, dictionary allocation,
refcounts/GC, rich-comparison mutation/error or machine runtime.

## Causal receiver histories and aliases

`SourceSetStoredMembership` supplies key changes for every normal call, including
resize, and for the actual pre-resize-allocation error write.

`SourceSetObjectStore` records object identities and observed stored fields.
Requests, branches and costs are ghost observations of the same receiver's
chronological calls; no history list is added to the runtime implementation.
Fresh birth initializes the literal eight-slot state. A receiver call reads that
object's current fields and executes the same stored-field kernel. Other object
identities are framed; every alias to the receiver observes its new state.
Successful request histories concatenate by a proved driver-composition lemma.
The final allocation error records the actual modified key/count state and stops
the driver. Valid histories, counter matching and capacity bounds follow from
empty-store construction, including the error outcome.

This is an identity/reference frame, not a native separation-logic theorem about
malloc blocks, table pointers, small-copy buffers or freed objects. Stable value
interpretation remains an ordinary input; dynamic value/refcount frames are open.

## Literal graph references, calls and guards

`SourceGraphSetObjects` resolves succ/pred dictionary references to current object
identities. Fresh allocations derive liveness and injectivity of graph references.
Succ and pred receivers are distinct even when the edge is a self-loop. Shared
references outside these graph slots remain observable through the object-store
alias model. Rebinding updates the current reference, not a historical vertex-wide
set that would survive every new birth.

The public remove wrapper raises KeyError on the kernel's missing-discard branch.
It is not classified as normal remove. The driver retains both this error and
resize-allocation failure, stopping before the next source call. Partial writes
are retained; neither the graph pair nor rejected insertion is assumed atomic.

`SourceGraphSetUpdates` derives exact incoming and outgoing membership changes
from the first succ call and second pred call, and preserves adjacency
correspondence when both calls return normally. All other graph references are
framed through internally derived injectivity. Self-loops and repeated adds are
included. Normal remove entails the found branch. The proof does not assume a
wanted new adjacency relation or erase the intermediate state.

`SourceGraphSetConstructors` derives the root's pred-before-succ and endpoints'
succ-before-pred birth prefixes from ordinary successful allocation provenance.
The actual succ-presence guard is retained, and rereading it after the first
endpoint proves that a self-loop skips the second birth. Complete ordered
edge-call execution exists from ordinary live, ready and stable-key inputs, with
either normal or error outcome; two successful calls are not assumed.

These are source set/dictionary prefixes at the callback handoff. Whole caller
branching, callback heap effects, actual dictionary errors, batch copies and later
pruning are explicitly outside this batch. The root/endpoint allocation lemmas
cover successful allocations, not every native allocation failure.

## Incoming tables and historical capacity

`SourceGraphSetHistory` derives normal-object readiness through the same global
trace. It reads each incoming table through its current pred reference. Ghost
history matching, mask/used/fill and allocated capacity are derived from actual
births and calls; completed per-node histories and final counter matching are
not premises. Absent vertices receive the ordinary empty extension used by total
table functions; this does not allocate a phantom graph object.

`sourceGraphSetRun_incoming_history` derives
`SourceSetHistoryRepresentation` for these actual observed incoming tables.
`sourceGraphSetRun_incoming_capacity_sum` derives their aggregate bound
`8*|vertices| + 8*sum historicalPeakUsed`. This discharges the prior conditional
history premise at this API/identity boundary and can feed both previously
audited TREE-branch predecessor iterator bounds. Historical peak is computed
from each receiver's calls. It is not bounded by current degree or current n.
The remaining native heap and graph lifecycle premises are not declared closed.

## Audit and next job

Six modules register 88 public roots. Focused guarded verification passed through
`SourceGraphSetConstructors` with 316 dependencies. The preceding failed periodic
checkpoint identified three omitted membership audit entries; all are now
registered along with the rest of this batch. The unchanged full guarded checker passed at 2026-10-06T21:51:09.279839+00:00
with 379 sources and 3737 roots. Current source/claim/paper digests match and all
88 roots have accepted logical axioms only. Inventory and ledgers agree.

Only the four existing cost rows gain scoped roots and remaining-work text; no
status is promoted. Both papers and the persistent Goal remain incomplete.

Next: literal `succ_to_pred` dictionary/successor-iteration construction and
isolated-node pruning/rebirth; prove native owned/shared table, small-copy,
pointer-lifetime, refcount and dynamic value frames; extend copy/merge/clear and
rejection rollback without assuming restoration (particularly for duplicate
edges); instantiate concrete integer hash/equality/casts. Remaining physical
containers, later stages, backend, correctness/corrections, complete runtime
arithmetic and empirical provenance are unchanged obligations.


Constructor/lifetime batch: five modules register 80 roots. Ordinary dictionary unbinding, retained aliases and successful final-release provenance preserve actual receiver histories and allow released identities to be reused with empty new-birth histories. Literal stored-length prune guards derive empty keys; succ-before-pred deletion preserves root/other references and adjacency, and the self-loop second guard is retained. The SAME succ_to_pred dictionary births and ordered pred[y].add(x) calls derive normal incoming membership, collector-compatible tables and count/history capacity matching from ordinary source/graph representation and the prior lifetime trace. Every outgoing object record is framed even on allocation-error outcomes, and complete table iterator yields retain the actual dictionary/table order. Native allocation/refcount/heap/callback and lazy constructor error-prefix iterator charges, copy/merge/clear/rejection rollback and all prior full-paper obligations remain open. See [SOURCE_GRAPH_CONSTRUCTOR_LIFECYCLE_REVIEW.md](SOURCE_GRAPH_CONSTRUCTOR_LIFECYCLE_REVIEW.md). No cost-row status or paper flag is promoted; the persistent Goal stays active.
