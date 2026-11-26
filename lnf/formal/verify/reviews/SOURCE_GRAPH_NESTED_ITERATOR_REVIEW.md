# Lazy nested successor iteration in succ_to_pred

## Source and scope

The unchanged source is `graph.py:398-403`, SHA
`d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd`.
The constructor creates the incoming dictionary and sets, then iterates source
dictionary keys and each actual successor table, calling `pred[y].add(x)` after
each yield. The pinned CPython iterator scan remains the previously reviewed
`setiter_iternext` at commit `0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`.

This batch closes the lazy decoded-table scan/next/call chronology and represented
normal or failed-set-add outcomes. It does not prove native iterator creation,
object/dictionary allocation failures, byte/pointer/refcount/GC ownership,
hash/equality/type/protocol/interpreter costs or installed vendor realization.
Births still use ordinary successful fresh allocation provenance. Dictionary
key order and stable decoded exact-set representation remain ordinary API inputs.

## One physical row

`SourceGraphPredRowIterator` expands repeated actual `pythonSetNextScan` calls.
The suffix represents the physical iterator cursor's remaining table, not runtime
list precomputation. NULL/dummy slots are scanned; a live key is yielded before
the same current pred receiver is called. A successful call continues at the
actual remaining suffix. A failed call stops immediately, retaining its actual
set-key/count partial write. Exhaustion makes a final unsuccessful next call;
an add failure makes no later next call.

Found scans derive positive progress and a shorter suffix from the literal scan
partition. Strong induction constructs complete finite row execution from
ordinary live receiver/key/allocator inputs, without assuming successful adds.
Projection preserves the same receiver/kernel transitions, outcome and final
state as the preceding request driver. Executed calls are an exact prefix of
the physical table's key order. Later unexecuted keys are ghost trace suffixes;
they incur no scan or call charge.

Every row inspects at most its table capacity. Its actual next-call count is
`executedAdds + (0 on failure, 1 on exhaustion)`. Normal rows inspect the whole
table and execute every yielded add. Dictionary references and every outgoing
object record are framed through the same calls; frozen iterator fields/tables
are derived at this identity/decoded-array boundary, not postulated outputs.

## Nested loop and exact prefix

`SourceGraphPredNestedIterator` starts each row from the table read through its
actual current successor reference. A row failure returns before another source
vertex or table is scanned. Ordinary dictionary next API calls include final
exhaustion only when the outer loop completes. The same source-edge request
driver is a proved projection, including its actual error state. The two driver
composition lemmas preserve normal prefixes and append only unexecuted raw
requests after an already established error; they never execute those requests.

`SourceGraphPredIteratorWork` derives the whole executed prefix and aggregate
charges from scan partitions and outgoing receiver frames. For n dictionary
vertices, m actual source edges and the original successor table capacities:

- executed adds <= m;
- inspected set slots <= sum of allocated successor capacities;
- set-next calls <= m+n;
- outer dictionary next API calls <= n+1.

The exact identity is `setNextCalls = executedAdds + (dictionaryNextCalls-1)`.
On normal completion, every source table is completely scanned, all m adds are
executed, set-next calls equal m+n, and dictionary-next calls equal n+1. On the
failed-add outcome, the last yielded key and its scan are counted and all later
work is omitted. These are operation counts, not constant-time hash, dictionary
iteration, allocator, refcount or machine-time assumptions.

## Actual constructor, histories and collector tables

`SourceGraphSuccToPredIterator` composes the preceding literal incoming births
with that same nested iterator execution. Exact dictionary domain/key uniqueness,
ordinary successful fresh receiver identities and input edge closure are retained.
The existing constructor membership, incoming history and collector-table results
apply to the same output through a proved trace projection.

Outgoing count/history representation follows from the current receiver histories
and readiness. Thus inspected slots are also bounded by
`8*n + 8*sum computedHistoricalPeakUsed(succ[v])`. No wanted density, current
degree/registry-size replacement for historical peak, accepted constructor output
or completed per-node history certificate is supplied.

Bounded execution exists from the prior actual lifetime trace and ordinary
dictionary/key/allocator inputs, with either normal or failed-add outcome.
Normal actual incoming tables derive both `SourceIncomingSetTables` and
`SourceSetHistoryRepresentation` for the existing collector/iterator proofs.
The table and metadata result is derived; the ordinary input graph/successor
representation is the premise. Native/whole caller/runtime realization stays open.

## Audit and next job

Four modules register 50 roots. Focused guarded verification passed through
`SourceGraphSuccToPredIterator` with 325 dependencies. Full unchanged guarded audit passed at 2026-10-06T22:37:33.538082+00:00 with 388 sources and 3867 roots. Current Lean/claim/paper hashes match; all 50 new roots have accepted logical axioms only. Every preceding Lean source is preserved except imports/audit registration. Inventory and ledgers agree. Only four cost rows gain scoped roots/remaining text; no status is promoted.
Both papers and the persistent Goal remain incomplete.

Next: native owned/shared set-object/table representation and allocator, small-copy,
alias, pointer-lifetime/refcount and dynamic value/callback frames. Then copy/
merge/clear/rejection rollback, concrete integer hash/equality/casts and remaining
containers, later stages, backend/correctness, full asymptotic arithmetic and
empirical provenance. Preserve all original resource/checker guards and witnesses.


Native word memory/layout batch: six modules register 119 roots. Live allocation subviews and owned primitive traces derive aligned address/range and other-object frames. Signed cached hashes and pointer words decode to SAME entries; actual key/hash stores project to SAME indexed array mutations. The explicit non-trace eight-byte ABI derives stored birth fields and borrowed smalltable, and embedded scratch-copy staging preserves saved old entries while blanking aliased smalltable; used is unchanged and scratch is disjoint from the whole object. These are conditional word/layout/primitive-effect proofs; full native calls/rehash/free/refcount/GC/dynamic value/callback/ABI/binary/runtime remain open. Finite host observations/header digest are separate evidence. See [NATIVE_SET_MEMORY_REVIEW.md](NATIVE_SET_MEMORY_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.
