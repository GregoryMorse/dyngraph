# Iterator client release and literal reference counters

Initial verified Stop checkpoint: 20261007T035615Z-50f89c392ea5,
commit 50f89c392ea5ddf67fd82bfb5126ccb5cdd7fa1f: 465 sources/4491 roots.
The preceding turn made verified progress (28 actual created-constructor roots)
and its immutable audit passed. This turn completes its next client owner/
release/retired-constructor job and starts literal counter realization.
Lean 4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

## Reviewed immutable source

Re-read primary
[setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
through web tools. setiter_dealloc untracks before any callback, conditionally
decrements si_set, then deletes the GC object. Normal next exhaustion clears
si_set before decrementing the set; an early caller stop may retain si_set.
Those orders inform the client-field read/release projection and upcoming
refcount/GC work. The current primitive release does not implement or certify
those library operations or callbacks.

Re-read primary
[object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/object.h).
The ordinary counter increment updates ob_refcnt; decrement stores the decremented
count before testing zero and invoking _Py_Dealloc. Debug accounting and trace
header variants are separate configurations. No new installed source/binary/ABI
or configuration observation is claimed.

## SAME whole owner and row release

SourceNativeSetIteratorOwner derives whole payload owner survival from the SAME
stored-call prefix/resize/original-pointer release path, including failing adds.
This extends borrowed-view preservation: it supplies the actual owner required
by primitive release. Row memory validity and updated protected iterator ranges
are derived, not supplied as final output certificates.

Retire removes the actual owner and invalidates its client words. Arbitrary
separated live views/words and whole owners survive; set receiver fields,
external whole-table owners, scratch and normal full current readiness are
retained. This logical invalidation is not a claim that physical free clears
memory, and retired addresses may later be reused by a fresh current allocation.

Release exposes the actual current owned si_set read BEFORE its primitive lease
release. ReleasedRow binds this to the SAME created row's returned fields/owner
on normal completion or failed add. A None allocation creates no payload and
performs neither read nor release. Failed add keeps its partial native set write;
release preserves source records/binding/separation without pretending that a
failed receiver regained full lookup readiness.

ReleasedNested releases each created client payload before advancing another
vertex; both normal/error exits clean it up in this projection. Primitive
freshness is checked against the actual retired registry, so address reuse
needs no artificial global no-reuse assumption. ReleasedConstructor composes
the SAME incoming-object birth prefix with these rows. Normal output derives
incoming transpose and readiness. Every outcome preserves outgoing records and
actual source-event/cost prefix, with caller allocation errors distinct from
represented failed set-method events.

For n enumerated vertices, m original successor-key entries and C original
outgoing capacity sum: inspections<=C, next APIs<=m+n, iterator allocation
attempts<=n, dictionary-next APIs<=n+1, release-field reads<=attempts, and
next+release primitive read/write events<=2*C+10*(m+n)+n. Allocation/GC/refcount/
callback/library/time costs and C<=O(m) do not follow from these source counts.
Initialization reset events remain exposed separately by preceding birth roots.

## Literal reference counter body

NativeReferenceCount uses the actual initialized owned counter word, positive
count and ordinary signed overflow guards. It derives the SAME increment or
decrement read/store result, signed result bound, two primitive events, exact
zero/type-deallocator handoff and unrelated word frames. A zero handoff is
explicit; no destructor callback is silently replaced by a no-op.
SourceNativeSetReferenceFields derives counter subviews from actual owned set
and iterator payload layouts, and proves that those SAME counter writes retain
iterator fields and set metadata/table words BEFORE a possible callback. The
reference header word changes, so no whole-object word frame is asserted.

Counter birth values and actual alias/reference accounting, set INCREF before
iterator field initialization, normal versus early set DECREF, yielded-key
and iterator counters, type deallocator and GC/header/track/untrack/library
binding remain to compose. Ordinary non-debug/non-trace-header conditional
layout is not a new installed ABI/configuration/source-binary certification.

NEXT: bind literal set increment/decrement to SAME iterator creation and normal
NULL detachment versus early teardown; derive retained counts from actual
alias/birth/reference accounting, include yielded-key and iterator counters,
then native type/GC/header/deallocator/exception/dictionary implementation.
All prior later-stage/root/LCA/sort/snapshots/transactions/DFS/cache/backend,
full corrected arithmetic/d meaning/correctness/refuted corrections and actual
empirical provenance remain required. Neither paper nor Goal is complete;
existing runtime booleans and claim statuses remain unchanged.

## Audit

Full unchanged guarded audit passed at 2026-10-07T04:13:22.604467+00:00 with 476 Lean sources and 4543 declaration roots. All 52 new roots use only accepted logical axioms; all 4491 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All existing runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.


Iterator set-reference binding: six modules add 30 roots. SAME fresh client allocation, set INCREF, field initialization, actual scan/pred-add row, one set DECREF and client retirement share their current heaps. The row frames the acquired count; normal NULL-detached and failed-add attached teardown both restore the initial positive count without a set type-deallocator handoff. Allocation failure changes no count and emits no field events. Exact acquisition/exit events are 8+3, separate from actual next and set-call events. Every actual packet preserves source projection/outgoing records/binding/separation; normal readiness and predecessor membership are derived. Scope uses an ordinary initialized positive signed-safe set count; iterator header/type/GC allocation, global birth/alias counts, yielded-key/iterator references, native dictionary/callback/byte/runtime and full-paper obligations remain open. See [NATIVE_ITERATOR_SET_REFERENCE_REVIEW.md](NATIVE_ITERATOR_SET_REFERENCE_REVIEW.md). All claim statuses and preceding runtime/paper flags remain unchanged; Goal active.
