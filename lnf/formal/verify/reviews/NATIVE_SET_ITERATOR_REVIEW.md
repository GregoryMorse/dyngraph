# Native iterator payload, fields and finite rows

Preceding verified checkpoint: 20261007T030942Z-3bba1aa3cca1,
commit 3bba1aa3cca17d35c18e9c5f6f2c682a1fd7de55: 445 sources/4381 roots.
The setup turn observed a focused SourceRehangTrace pass and a full audit
failure in the unfinished new iterator cursor proofs. This turn repaired the
actual field substitution and exhausted cursor/used proof obligations, then
continued the substantive field-to-row proof job. Lean 4.35.0-rc3,
commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

## Reviewed source and client scope

The previously reviewed immutable primary
[CPython setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
provides set_iter and setiter_iternext. Under the explicit eight-byte layout,
the six-word/48-byte iterator payload has header words 0/1 and client fields
si_set, si_used, si_pos, len at byte offsets 16,24,32,40. Primitive fresh
payload provenance supplies only valid bounds/disjointness for actual allocator
success, without assuming successful allocation. PyObject_GC_New/type/header,
refcount, tracking and allocator metadata are separate implementation interfaces.
In particular, old word frames here concern client field writes and payload
allocation, not the whole C set_iter, which also increments the set refcount.

## Actual initialization, tests and writes

SourceNativeSetIteratorFields and Birth allocate an uninitialized client
payload, then execute six literal initialization events: store set pointer,
read current set used, store saved used, store position zero, read current used
again, store len. Both reads occur on the actual intermediate shared heap.
Freshness derives old receiver/scratch separation and retained words/readiness.
An actual None allocation response leaves the registry unchanged, without reset.

Guard proves detached next reads only si_set. Attached size mismatch reads saved
and current used and stores the 64-bit encoding of signed -1 before error.
Signed decoding comparison and the sticky/current inequality are explicit;
the latter requires the ordinary positive signed range bound. Exceptions and
refcount/GC are not inferred from these field events.

Tests separates short-circuit key tests from the active return read. Advance
writes si_pos first, reads len, stores len-1, then reads the active key on that
UPDATED heap. Exhaustion writes si_pos=capacity+1, then NULL si_set; len and
saved used are retained, with len zero derived from exhausted stable suffix.
All accesses are owned and initialized; no out-of-bounds key read is executed.
Next composes actual guards, position/table/mask loads and those SAME advances.
Frames concern client words, not exception/refcount/callback/library operations.

## Created cursor and actual pred calls

Cursor derives the initial physical interval and len from current birth fields
and set count equality. A yield derives the remaining physical interval and
len decrement; exhaustion derives NULL and len zero. StableNext derives the
normal guard and SAME next result without a wanted next/output premise.
Frame and GraphIteratorFrame update the shared registry heap with the iterator
writes before the pred add; SAME add effects retain iterator ownership/fields,
new table separation, outgoing record and remaining physical interval. Reference
uniqueness proves receiver distinction even for graph self-loops. Arbitrary
same-size mutation of the iterated set is outside this stable-cursor interface.

GraphIteratorRow constructs a finite row by decreasing the actual physical
suffix, using each current-heap next followed by pred[target].add(source).
A failed add retains its native write and stops before another next. RowWork
starts from the actual graph reference/current completed object record, then
actual iterator allocation response: None emits no set-call event and starts
no row; Some initializes the payload and executes that SAME finite row.
The resulting source calls/events/costs project to SourceGraphSetRun. Iterator
writes are real heap effects, so this is not claimed to be a NativeGraphCallRun
which omits those intervening writes. Actual slot inspections are bounded by
original suffix capacity; next API count <= suffix key count+1, and event/cost
counts agree. Compiler load counts, library/hash timing and full asymptotic
costs do not follow from source primitive counts.

## Remaining and next proof job

Derive all-outcome row iterator words/ownership/binding and normal current
readiness/detachment, literal word-expression charges, then compose these actual
iterator-created rows with the outer constructor and same incoming birth prefix.
Iterator lease retirement/client cleanup, actual allocator/type/GC/header,
INCREF/DECREF/exception/dictionary-slot/errors, callback/dynamic values, installed
vendor/source-binary/byte/compiler/ABI/integer/hash/equality/machine and full
runtime remain open. Earlier attached body/nested transpose theorems remain
preserved; their broad whole-iterator flags remain false. Four cost rows gain
scoped roots and remaining text only; all statuses, other 183 rows, top metadata,
both paper flags and protected inputs remain unchanged. Both papers remain
incomplete; the persistent Goal stays active, reducible first.

## Audit

Full unchanged guarded audit passed at 2026-10-07T03:43:06.244873+00:00 with 457 Lean sources and 4463 declaration roots. All 82 new roots use only accepted logical axioms; all 4381 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. Every existing runtime boolean and both paper flags remains unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.


Native created-iterator constructor batch: eight modules register 28 roots. SAME next/row outputs derive owned iterator words, shared binding/separation, outgoing record and normal NULL pointer/final cursor/zero len/current readiness. Source event/cost prefix and iterator allocation versus failed-set-call distinctions are retained. Actual current iterator-created rows compose the outer order and SAME incoming-object birth prefix; normal output derives incoming transpose, and all outcomes frame outgoing records. With n enumerated vertices, m original successor-key entries and C original outgoing capacity sum: inspections<=C, next APIs<=m+n, iterator allocation attempts<=n, dictionary-next APIs<=n+1 and literal next read/write events<=2*C+10*(m+n). Source counts do not establish machine timing or C<=O(m). Scope remains conditional aligned-word client payload/field/API binding; actual iterator lease retirement/GC/type/refcount/exception/dictionary/byte/full runtime remain open. NEXT: whole iterator owner survival and normal/error teardown/lease retirement, then actual refcount/GC/type/exception and dictionary implementation. All prior full-paper obligations persist; existing runtime booleans, statuses and paper flags remain unchanged. The Goal stays active. See [NATIVE_CREATED_CONSTRUCTOR_REVIEW.md](NATIVE_CREATED_CONSTRUCTOR_REVIEW.md).
