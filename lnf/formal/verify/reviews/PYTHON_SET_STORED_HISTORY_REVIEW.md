# Stored counters and actual mutation histories

## Reference and boundary

The immutable upstream CPython 3.9.25 release remains commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`.
The literal set-call/resize bodies are in
[Objects/setobject.c](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c).
The actual pre-multiplication `PyMem_NEW` guard was inspected in
[Include/pymem.h](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/pymem.h).
Installed vendor-source/patch/binary and full source-blob binding remain
unverified. These are finite decoded array, stored-field and primitive
allocator-response proofs, not complete heap/machine runtime.

Arrays retain actual slot contents and indexed writes. C mask+1, used and
fill are explicit stored fields. No counter-recomputing traversal, different
container/hash implementation, wanted cost or accepted whole repair/output
is substituted. Hash/equality are the preceding stable non-Unicode key API;
concrete integer/type/valid-hash/cast and callback/error bindings remain open.

## Allocator guard and derived word ranges

`PythonMemoryNew.lean` expands the pinned type-oriented allocation guard.
An oversized request returns failure before multiplication; a passed request
calls the explicit allocator response. Actual primitive success derives
the guard and byte-product range. Guard rejection and allocator failure are
both represented; allocation is not assumed always successful.

`SourceSetAllocationState.lean` records ordinary power-of-two table,
embedded eight-slot and dynamic allocation provenance. With element
footprint at least eight bytes, the guard derives capacity below 2^60 and
at most 59 index bits. Valid array metadata then derives signed counter
increments, the literal two/four-used minimum and unsigned multiplication
bounds internally. This uses an ordinary type footprint/layout premise;
the installed ABI/allocator/ownership realization is not inferred from it.

## Complete stable-key call and error state

`SourceSetMutationCall.lean` composes the SAME actual lookup, returned-index
slot write, wrapped resize guard, primitive allocation response and complete
rebuild. Existing-add, unused-add with retained capacity, unused-add with
resize, missing-discard and found-discard are retained. A rejected or failed
resize allocation is also retained.

That allocation error occurs after the new key/hash and incremented used/
fill have been written. The model keeps this actual partial state and old
capacity. It does not falsely roll back that write. Complete single-call
existence is derived from normal input metadata/layout and primitive responses
with either normal or error outcome. Successful calls derive the metadata
step, allocated shape and key/cache/placement invariant; every actual call's
lookup has the preceding capacity-dependent bound and safe reads. The other
physical and implementation costs are not claimed complete.

`SourceSetMutationHistory.lean` supplies the array projection and finite
request-driver construction. It stops at the actual final allocation error,
retains that call's cost, and distinguishes its partial result from the
successful prefix. From birth, computed metadata matches that prefix's
literal branch walk. Returned capacity stays within the derived peak bound
even when the last call fails. No whole-driver success is a premise.

## Literal stored-field driver

`SourceSetStoredFields.lean` makes the C metadata explicit alongside the
same array. The guard and minimum read stored fill/used/mask+1; the writes
increment, decrement or reset those stored fields. They do not derive their
values by executing an array traversal. Actual array/count matching is
established at empty birth and preserved after every call, including the
partial allocation-error write. Found-discard's positive used count is
derived from its actual active slot, preventing signed decrement underflow.

The stored-field program projects to the preceding array kernel only under
that maintained prefix invariant. The projection preserves the same lookup,
physical write, allocator branch, rebuild, costs and outcome. Existence of
the stored-field call is constructed, not a supplied accepted result.

`SourceSetStoredHistory.lean` extends this to the full finite request driver.
Every successful prefix preserves counter/array matching, normal metadata
and allocation provenance, enabling the next actual call. The final error
also preserves field/count matching while retaining its changed key/count
state. Request order and every recorded cost are retained in the projection.

From empty birth, the actual stored-prefix fields equal the computed literal
metadata walk. Final allocated capacity is at most
`8 + 8*computedSuccessfulPrefixPeak`, for normal and allocation-error results.
Completed per-node histories consequently DERIVE
`SourceSetHistoryRepresentation` and its aggregate capacity bound. The old
current-table/history count matching is no longer stipulated for these
supported birth/add/discard/resize paths. The existing two TREE-branch
iterator bounds can consume that derived representation.

## Remaining work and audit

Primitive allocator responses are per-call environment data, with failures
retained. Actual malloc blocks, live ownership/disjointness, aliasing,
embedded small-copy, pointer lifetimes/dynamic object-value frames, byte/ABI,
refcount/GC and exception state are unverified. Concrete graph-object birth/
update/copy/merge/clear/rollback paths must still be bound to these actual
per-set histories. Integer hash/equality/casts/type/protocol, dictionary/sort/
list/interpreter/machine costs, backend/correctness and empirical obligations
remain open. A historical peak bound is not silently equated with current
graph degree or constant-time lookup.

Six modules register 77 roots. The focused guarded build passed through
SourceSetStoredHistory (310 dependencies) under Lean 4.35.0-rc3. The full
unchanged guarded checker passed on 2026-10-06 at 21:18:08 UTC with 373
sources and 3649 roots. All 77 new roots and prior correction roots are
included with accepted logical axioms only; current Lean/claim/paper digests
match. Four cost
rows gain scoped roots without status promotion; all other 183 rows and
original manuscript/algorithm/checker inputs remain unchanged. Both papers
are incomplete and the persistent Goal stays active.

NEXT: bind per-set stored-field histories to literal graph-object constructors
and updates, prove owned/shared heap frames and extend copy/merge/clear/
rollback paths, then instantiate concrete integer and remaining runtime
bindings. All original completion gates remain unchanged.


Graph receiver/history batch: six modules register 88 roots. Fresh set-object identities and literal succ/pred dictionary receivers derive causal stored-counter histories, graph-reference liveness/injectivity, alias observation and other-object API frames. The SAME ordered succ[a] then pred[b] calls derive both adjacency updates, including self-loops and repeated adds; remove distinguishes missing KeyError and allocation errors retain actual partial writes. Root and endpoint birth orders and the succ-presence/self-loop guard are proved, and ordered edge-call execution exists with either normal/error result from ordinary registered/stable-key inputs. Actual incoming-table history/count matching and aggregate historical-capacity bounds now follow from the global receiver trace, without supplied completed per-node histories. These are dictionary/set API identity proofs; native heap/table ownership, dictionary errors, callback/value/refcount/GC effects, succ_to_pred, pruning/rebirth, copies/merge/clear/rejection rollback, concrete integer/vendor/machine and remaining whole-update obligations stay open. See [SOURCE_GRAPH_SET_OBJECT_REVIEW.md](SOURCE_GRAPH_SET_OBJECT_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.
