# Iterator header birth, row frame and destructor-load prefix

Initial verified Stop checkpoint: 20261007T045009Z-3e86312ac4e5,
commit 3e86312ac4e553cc13a3260dfd105f3cdb4fc5f8: 482 sources/4573 roots.
Previous turn: verified progress, 30 set-reference acquisition/balance roots;
its independent immutable Stop audit passed. Lean 4.35.0-rc3, commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Primary source review

The immutable CPython revision is 0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847.
Reviewed through primary web tools this turn:

- [cpython/objimpl.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/cpython/objimpl.h): _PyObject_INIT stores type, tests type flags for HEAPTYPE, conditionally increments a heap type, then calls _Py_NewReference.
- [typeobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/typeobject.c): PyType_GetFlags returns the stored type flags.
- [object.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/object.c): _Py_NewReference has a conditional tracemalloc hook and debug/trace variants, and stores count one. _Py_Dealloc loads the type's destructor before invoking it.
- [cpython/object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/cpython/object.h), [object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/object.h): the conditional non-trace eight-byte layout gives type pointer offset 8, tp_dealloc offset 48 and tp_flags offset 168; HEAPTYPE is bit 9.
- [setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c): static PySetIter_Type selects setiter_dealloc and DEFAULT/HAVE_GC flags. Successful GC_New precedes set INCREF and client fields; tracking follows them.
- [gcmodule.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Modules/gcmodule.c), [pycore_object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_object.h): GC allocation initializes its prefix and may invoke collection before returning for object-header initialization. Tracking/untracking manipulate actual GC-list links. GC_Del frees the allocation's GC-prefix pointer.

No new installed configuration, compiler layout, vendor/source-binary or
machine binding is inferred from this source review.

## Derived header birth and actual row

NativeObjectHeader explicitly separates the two-word object header from the
22-word type prefix. The conditional static non-debug/non-trace/non-tracemalloc
word body stores type, reads owned initialized tp_flags on the updated heap,
checks HEAPTYPE bit clear, then stores count one. Header count/type and three
actual owned events are derived; separated initialized words are framed.
Ordinary live type prefix/flags, range separation and pointer bound construct
the body. The heap-type and tracing/debug branches remain outside this body.

HeaderFrame derives current set/registry readiness through header writes and
header preservation through literal field initialization, detached/changed-size
next guards, normal advance and every actual pred-add call. Whole finite rows
retain the header and live owner through both normal and failed-add paths.
The proof derives frames from actual writes/owned call regions; no final header
or frame certificate is an ordinary row input.

HeaderAcquire binds fresh primitive payload allocation, actual header init,
set counter INCREF and literal field initialization on SAME chronological
heaps. Birth count one/type pointer, current set count+1, fields, owner,
protected ranges and readiness follow. Actual malloc None changes no registry
and executes no header/reference/field events. Initial graph/client readiness,
owned static type prefix/flags, positive signed-safe set count and fresh
primitive allocation provenance construct this acquisition.

HeaderRow builds that acquisition then the SAME actual finite field scan/pred
add row. Every actual packet retains binding/separation, live header count one
and type pointer; normal full readiness and actual source-run prefix follow.
This is the header/client body prefix before composed exhaustion set DECREF,
caller iterator DECREF and destructor/GC teardown. It does not certify full
native next/return or full iterator protocol.

## Loaded type/destructor before callback

NativeObjectDeallocatorLoadRun performs actual owned initialized object-type
and descriptor-destructor loads. NativeReferenceDeallocatorHandoffRun composes
an actual count-one DECREF/store-zero with these reads on the decremented heap.
Count zero, owned event run and four events are derived. Ordinary physical
header/type-descriptor fields and live separated ranges construct the prefix;
no destructor result or no-callback certificate is assumed. The loaded function
pointer is exposed for callback handoff, not treated as an executed no-op.
Connecting the SAME created row to its maintained type descriptor, exact
normal/early decrement ordering and actual setiter_dealloc callback remains
required. This prefix alone does not certify an arbitrary loaded callback.

## Charges and remaining work

Header-aware creation exposes 11 actual word events (three header, two set
reference, six client fields), or zero on allocation failure. Actual row event
and set-call cost lengths agree; inspections<=original capacity, next chunks
<=original keys+1, next read/write events<=2*inspections+10*next chunks. The
separate zero-DECREF/destructor-load prefix has four events before callback.
No GC/allocator/tracing/library/hash or machine-time charge is certified by
these source word counts; C<=O(m) and full corrected arithmetic remain open.

NEXT: derive the actual GC-prefix WHOLE allocation and iterator/header subviews,
zero prefix and collection effects; bind literal track/untrack and descriptor
survival to the SAME row; compose normal set DECREF before iterator zero-DECREF/
destructor versus attached early teardown. Include yielded-key/global alias
counts, actual callback/GC_Del/free/exception/dictionary/byte implementation.
A six-word client owner is not the physical GC allocation owner. Debug/trace/
tracemalloc and heap-type variants, installed binary/layout and the remaining
later-stage/root/LCA/sort/snapshots/transactions/DFS/cache/backend/full corrected
arithmetic/d meaning/correctness/refuted corrections and empirical provenance
remain required. Every claim status and preceding runtime flag stays frozen;
neither paper nor the Goal is complete.

## Audit

Workspace full unchanged guarded audit passed at 2026-10-07T05:01:48.586918+00:00 with 486 Lean sources and 4606 declaration roots. All 33 new roots use only accepted logical axioms; all 4573 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Four modules/33 public roots are registered. Only four cost rows gain roots/
remaining text. Trusted Stop audits the immutable checkpoint after this turn.


Physical GC-prefix/owner batch: five modules add 51 roots. An eight-word whole allocation at GC base supplies the returned six-word iterator and header/prefix subviews; two literal zero-prefix stores precede the still-pending generation-count/collection phase. Actual current allocation failure and old-client range/word/readiness frames are derived. Literal GC track/untrack bodies expose current owned reads, exact masked link writes and tracked/zero-next results, allowing a shared generation-head neighbor; their word-event counts are six and one-or-nine. SAME field/pred-add rows retain the whole GC owner and prefix through normal/failed-add outcomes. Whole-owner primitive release invalidates the payload lease. Global GC context/list invariants, int-byte generation/control/collection, actual header/reference/track/destructor/GC_Del composition, type/key/global aliases and allocator/callback/dictionary/byte/full runtime remain required. See [NATIVE_GC_ITERATOR_REVIEW.md](NATIVE_GC_ITERATOR_REVIEW.md). Prior runtime flags, all statuses and both paper flags stay unchanged; Goal active.
