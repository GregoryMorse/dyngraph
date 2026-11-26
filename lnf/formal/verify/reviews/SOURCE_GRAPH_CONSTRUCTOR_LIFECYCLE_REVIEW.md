# Successor-to-predecessor construction and graph-set lifetime

## Source and boundary

The unchanged `graph.py` source hash remains
`d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`.
`succ_to_pred` at 398–403 first creates one empty incoming set for every
successor dictionary key, then executes `pred[y].add(x)` in the outer dictionary
order and each successor set's physical iteration order. No sorting, synthetic
container or final predecessor relation replaces these operations.

The deletion framework at 1208–1216 performs edge removals and maintenance
callbacks before pruning. Its guard tests nonroot status and both stored set
lengths; dictionary deletion is succ before pred. The second endpoint guard
short-circuits a self-loop and reads the current state after the first pruning
and its node-removal callbacks. This batch proves each pruning prefix at its
actual guard-entry state. Callback field preservation and the composition across
node-removal callbacks remain open; no callback is silently treated as empty.

The ordinary API inputs are current dictionary references and their key-order
enumeration, successful fresh object allocation identities, stable decoded key
values, stored-field/array invariants and primitive set allocator responses.
Release/retention is lifetime provenance. Native object/table/dictionary block
layout, DECREF/destructors/GC, pointer lifetime, callbacks, installed ABI/vendor
binding, concrete hash/equality/casts and machine/runtime costs remain unfinished.

## Release, retained aliases and rebirth

`SourceGraphSetLifecycle` unbinds one actual dictionary reference. If another
reference retains the set, its observed fields and history remain. A successful
final release removes the receiver from the object store; a later fresh birth
can reuse that identity and starts from the literal empty stored state, with
empty ghost request/branch/cost history. No monotonically growing vertex-wide
history or permanent globally unique address is assumed.

The release flag records primitive lifetime provenance, not an added runtime
branch. Release requires no surviving tracked external alias. Existing graph
references are framed through their internally derived injectivity; external
alias reads are framed under the provenance condition. This proves an API
identity/reference frame, not native malloc/table-block separation or a proof
that CPython's actual refcount implements the recorded release flag. Dynamic
alias creation and actual DECREF/destructor realization remain open.

The extended lifetime driver preserves stored-field histories, current receiver
validity and normal readiness. Incoming-table/history matching and per-object
capacity bounds still follow through releases and new births. Released objects'
old peaks are not silently inherited by a new object. Retained objects' peaks
are not bounded by current degree or current registry size.

## Literal isolated-node pruning

`SourceGraphSetPruning` reads the stored used field for Python's set length.
Birth/call counter matching derives its equality with actual live-key count.
Thus the source guard's two zero tests derive empty incoming and outgoing sets;
emptiness is not an output certificate.

The source-ordered succ then pred unbinds are constructed, with retained/released
object outcomes supplied as ordinary lifetime provenance. Normal prefix
existence, missing post-prune references, other-reference frames and root
retention follow. The empty-node deletion preserves all decoded adjacency key
sets and adjacency correspondence. The b guard's self-loop skip is explicit.
Callers must supply actual current receiver bindings, so absent-node default
values do not turn an erroneous dictionary indexing operation into success.

## Dictionary births and predecessor additions

`SourceGraphPredBirthProgram` creates the new local pred dictionary, then actual
empty set receivers in the given successor dictionary order. The dictionary
key representation requires exact domain membership and uniqueness; it is not
an arbitrary subset of graph vertices. Successful allocation provenance derives
the ordered birth execution, current incoming references and empty incoming
tables. Every outgoing object record remains framed.

`SourceGraphPredAddProgram` runs the literal ordered `pred[y].add(x)` calls through
the same stored-field/lookup/resize kernel. Complete execution exists with either
normal result or the first allocation error and its real partial write. On every
outcome all outgoing object records, including arrays/counters/history, remain
unchanged. Normal incoming membership is exactly the old membership union the
processed source-edge list; it is derived from the actual calls.

`SourceGraphSuccToPred` composes the birth and add prefixes. The source edge list
is the literal dictionary order followed by each frozen table's memory-order
keys. The existing CPython iterator theorem proves the exact complete yield
order, table-slot inspections and next-call count for each such outgoing table.
No runtime list precomputation is substituted: edge lists are ghost observations
of that order. Deriving lazy physical scan/next charges for the final failed-add
prefix remains the next job; these complete-scan equalities are not presented as
exact error-prefix charges.

Normal predecessor membership, outgoing record preservation, normal readiness,
incoming historical-capacity matching and its aggregate bound follow from the
same constructor trace. `SourceIncomingSetTables` for the existing collector is
derived from ordinary input successor/graph representation, including key
uniqueness. The constructor can be reached from the prior global lifetime trace;
its current metadata and per-node histories are then derived rather than supplied
as completed-history certificates. Successful object/dictionary allocation is
still an input for the birth prefix; native birth allocation errors are not
claimed covered.

## Audit and remaining work

Five modules register 80 roots. Focused guarded verification passed through
`SourceGraphSuccToPred` with 321 dependencies. Full unchanged guarded audit passed at 2026-10-06T22:11:44.428386+00:00 with 384 sources and 3817 roots. Current Lean/claim/paper digests match; all 80 new roots have accepted logical axioms only. Every preceding Lean source is preserved except imports/audit registration. Inventory and ledgers agree.
Only the four existing cost rows gain scoped roots/remaining text, with no status
promotion. Both papers and the persistent Goal remain incomplete.

Next: thread the actual physical set-next scan through the nested predecessor
constructor, retaining the precise lazy error prefix and proving total slot/next
charges; then native owned/shared table/small-copy/allocator/refcount and dynamic
value/callback frames, copy/merge/clear and rejection rollback. Do not assume
duplicate-edge rejection restores the old graph. Concrete integer hash/equality/
casts, other containers/interpreter/runtime, later stages, backend, corrected
asymptotics, remaining correctness/corrections and empirical provenance stay open.


Nested constructor iterator batch: four modules register 50 roots. Actual set-next scans are interleaved with SAME pred[y].add(x) calls, and the failed-add outcome stops before another next/vertex scan while retaining the partial set write. Finite row/nested execution and outgoing field/table frames are derived. Every represented outcome has executed adds<=m, slots<=sum original allocated successor capacities, set-next<=m+n and outer dictionary-next APIs<=n+1; normal totals are exact. Actual receiver histories also derive the slot bound 8*n+8*sum computedHistoricalPeakUsed. The same output projects to prior constructor/collector/history tables, and bounded execution follows from ordinary lifetime/dictionary/key/allocator inputs without output, completed-history or wanted-budget certificates. Native iterator creation/object/dictionary birth exceptions, owned/shared table/heap/ABI/refcount/GC/type/hash/equality/callback/vendor/interpreter/runtime and all prior whole-paper obligations remain open. See [SOURCE_GRAPH_NESTED_ITERATOR_REVIEW.md](SOURCE_GRAPH_NESTED_ITERATOR_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.
