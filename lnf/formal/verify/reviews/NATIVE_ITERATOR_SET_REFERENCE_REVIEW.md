# Iterator set reference acquisition and balanced exit

Initial verified checkpoint: 20261007T041441Z-69bdc9aa0f62,
commit 69bdc9aa0f629be8cca47939d219b29b1e62f121: 476 sources/4543 roots.
The unfinished periodic capture failed in ReferenceExit; this batch fixes those
proof errors and completes acquisition/row/exit composition before full audit.
Lean 4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

## Immutable source and conditional interface

The already reviewed primary CPython revision is
[setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
and
[object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/object.h).
set_iter increments the set reference after successful iterator allocation and
before initializing si_set, saved used, position and length. Normal exhaustion
clears si_set then decrements the set; later XDECREF sees NULL. Failed-add early
teardown keeps si_set attached and reads it before decrementing. Decrement
stores the new reference count before the zero/type-deallocator test.

The primitive interface is conditional ordinary non-debug/non-trace-header
aligned eight-byte client memory. ob_refcnt is the object's first word;
set metadata.used is a different field. No new installed compilation-option,
ABI/vendor/source-binary or machine observation is claimed.

## Actual acquisition and current row

ReferenceRegistry derives shared current set-data readiness after actual owned
counter stores, before any callback handoff. Fresh primitive client payload
allocation preserves old initialized set/table/scratch words and owners.

Acquire reads the set counter on that allocated heap, stores count+1, then
initializes literal iterator client fields on the incremented heap. None leaves
registry and graph unchanged with no increment or field event. Ordinary initial
full client readiness, actual outgoing ref/current record, initialized positive
reference count, count+1<2^63, primitive fresh allocation provenance and valid
registered pred-add requests construct the run; no final count/row/frame or
cost certificate is an existence premise.

The initial physical cursor comes from those actual initialized fields and
current table/count representation. The SAME field row and pred-add calls
retain every outgoing-object word, including the acquired counter, through
normal and failed-add outcomes. Failed add derives attached pointer; normal
exhaustion derives NULL. Updated outgoing readiness and whole iterator owner
survival follow from the actual row, including failed-add partial native writes.

## One decrement and retirement

ReferenceExit executes one actual owned counter read/decrement/store. Normal
exit decrements after the row's NULL store and before the later NULL si_set
read. Failed-add teardown reads attached si_set first. Initial count>0 makes
count+1>1; this derives the false set deallocator handoff from the actual counter
body and yields the original positive count. No desired no-callback conclusion
is supplied as an ordinary existence premise.

Both paths then retire the client iterator owner. Ordinary updated range
separation derives retained set-counter words and invalid iterator lease;
logical invalidation does not assert physical zeroing or native GC free.
ReferenceRow composes allocation/acquisition, the SAME row and that exit on their
actual heaps. ReferenceRowPost proves balance for every actual packet, shared
binding/separation, retired lease, normal full readiness, unchanged source refs
and outgoing records, exact source-run projection and normal predecessor
membership. Caller allocation failure is distinguished from failed set-method
source events; the former runs no row or reference instructions.

## Actual source charges

Acquisition exposes the exact ordered two reference events followed by six
field-initialization events. Exit exposes three events: one si_set read plus
the two decrement events, in the normal/early order above. ReferenceRowPost
proves that exact event list, not merely its length. Created packets have 11
acquisition/exit primitive events; allocation failure has zero. These lists
exclude the separately exposed actual row next events and native set-call
instructions. Source-call/cost lengths agree, row inspections are at most the
original table capacity, next chunks at most original key count+1, and next
read/write events at most 2*inspections+10*next chunks. No machine or library
constant-time claim, nor C<=O(m), follows from these counts.

## Remaining

Initial positive set count remains an ordinary physical input. Its value and
signed increment room are not yet derived from complete set birth, dictionary
ownership, object aliases and actual global reference histories. This packet
needs composition through the SAME finite outer constructor with those counts.
The six-word iterator client buffer owns fields at offsets 16/24/32/40;
its header words remain uninitialized, and it does not model the physical GC
allocation prefix. Iterator header birth count/type, yielded-key INCREF/release,
iterator DECREF, actual GC new/track/untrack/type-deallocator/GC_Del,
exception unwind and dictionary implementation remain required. Debug/trace
variants, callbacks/dynamic values, allocator metadata/library/byte/compiler,
installed source-binary/integer/hash/equality/machine/full runtime stay open.
All prior later-stage/root/LCA/sort/snapshot/transaction/DFS/cache/backend,
full corrected arithmetic/d meaning/correctness/refuted corrections and actual
empirical provenance obligations persist.

## Audit

Workspace full unchanged guarded audit passed at 2026-10-07T04:49:01.004989+00:00 with 482 Lean sources and 4573 declaration roots. All 30 new roots use only accepted logical axioms; all 4543 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Six modules/30 roots are appended to imports and the axiom audit. Only four
cost rows gain these scoped roots and remaining text; no row status is promoted.
All preceding runtime booleans and both paper flags remain unchanged. Neither
paper nor the persistent Goal is complete. Trusted Stop audits the immutable
checkpoint after this turn.


Iterator header/dispatch prefix: four modules add 33 roots. Conditional static non-debug/non-trace/non-tracemalloc header initialization writes type, reads actual type flags, tests HEAPTYPE, then derives birth count one before SAME set INCREF/client fields. Actual created rows preserve that header and owner through normal/failed-add outcomes; creation charges are 11 word events, zero on allocation failure. Zero-DECREF plus actual type/destructor loads expose a four-event prefix before callback handoff. GC allocation/collection/prefix/track/untrack/free, callback/descriptor survival and teardown composition, yielded-key/global aliases/dictionary/byte/full runtime remain required. See [NATIVE_ITERATOR_HEADER_REVIEW.md](NATIVE_ITERATOR_HEADER_REVIEW.md). All preceding booleans, statuses and paper flags remain unchanged; Goal active.
