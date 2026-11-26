# GC generation count bytes and lazy collection guard

Initial verified Stop checkpoint: 20261007T051752Z-a432fdcf6f9b,
commit a432fdcf6f9b12af00b07d0d17a9d27ea6de5c87: 491 sources/4657 roots.
Previous turn: verified progress (51 GC-prefix/whole-owner/link-word roots),
independently confirmed by immutable Stop audit. Lean 4.35.0-rc3, commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Source and finite observation

Reviewed primary immutable CPython revision
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847 through web tools:

- [gcmodule.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Modules/gcmodule.c): count increments after zero-prefix stores. Its lazy guard compares updated count to threshold, then tests enabled, threshold again, not collecting, and no current error. TRUE sets collecting and invokes collector before clearing it. GC_Del decrements generation count only if positive.
- [pycore_gc.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_gc.h): generation threshold/count and runtime enabled/collecting are int fields; other fields include pointer-sized headers, context and statistics.
- [pycore_pyerrors.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_pyerrors.h): _PyErr_Occurred returns the current thread's curexc_type pointer.

Read-only sys.byteorder and native struct.calcsize(i/P) from current python3
observed little endian, four-byte int and eight-byte pointer. Timestamp/method
are in RUNTIME_ENVIRONMENT.json. This finite observation does not prove universal
ABI, actual GC structure offsets or installed header/vendor/source-binary.
The address facade assumes the conditional pointer8/int4 field layout; current
native interpreter/thread-state/address resolution remains required.

## Exact byte primitives and projected word frames

NativeByteMemory gives optional initialized bytes and little-endian scalar
load/store effects. Missing bytes are not replaced by zero. Scalar stores affect
exactly their byte range; four-byte store/load equality modulo 2^32, byte
validity, load ranges, byte ownership and actual owned event runs are proved.
Eight-byte word projection is computed from those SAME bytes. A separated
scalar write frames every initialized owned word client, using its full
8-byte footprint rather than only its starting address. Adjacent four-byte
fields can be preserved while their containing eight-byte word changes.
This primitive encoding interface does not certify a compiler or byte library.

NativeInt32Counter proves signed encode/decode and nonnegative signed-safe
increments on actual four-byte fields. The result count+1 and two byte events
follow from current owned bytes, count+1<2^31 and actual store/load semantics.
No C signed overflow is silently wrapped and no invented overflow branch is
inserted into source count++. Positive-only decrement has one read at zero,
or guard read/body reread/store at positive count, deriving count-1 and actual
one-or-three byte events. Nonnegative initial count and signed room remain
ordinary physical inputs, not yet derived from complete global GC histories.

## Actual lazy guard and SAME increment

NativeGCCollectionGuard explicitly covers all six short-circuit outcomes:
count not above signed threshold, disabled, zero threshold, already collecting,
current error, and collection requested. It reads exactly the executed suffix,
including the second threshold expression. Actual initialized owned byte reads
supply the signed comparison and Boolean tests. Every run gives the exact
collection-request criterion, a read-only event run and 2..6 guard events.
Negative threshold encodings are decoded for the signed comparison.

NativeGCAllocationControl derives unchanged threshold/enabled/collecting/error
fields from initial byte-range separation through the actual count store, then
constructs the guard on that SAME updated heap. Any actual combined run derives
count+1, exact collection request, owned event run, 4..8 primitive events and
separated word-client frames. No desired guard result, completed collector,
output header, frame, cost bound or global history is an existence premise.
TRUE is explicit collector handoff; the read-only guard does not execute or
certify collector effects. Counts are source scalar expression operations,
not compiler/machine loads, constant-time library bounds or full runtime costs.

## Remaining / next

Derive eight-byte store/allocation-to-byte word projection, then couple actual
GC whole allocation/zero prefix to this count/guard phase on one byte heap.
Bind actual context/layout field addresses and derive count nonnegativity/signed
room from global birth/free/collection histories. Discharge TRUE collector/
callback effects, including collecting stores and changed generation counts;
do not continue header initialization as if collection did nothing.
Compose SAME header/set references/track/row/normal versus attached early
teardown/iterator zero-DECREF/destructor/untrack/GC_Del and whole release,
with global list/type-descriptor/key/alias histories. Debug/tracing/heap-type,
exception/dictionary/allocator/library/byte/compiler/installed-binary/integer/
hash/equality/machine/full runtime and C<=O(m) remain open. All remaining
later-stage/root/LCA/sort/snapshots/transactions/DFS/cache/backend Delta,
corrected arithmetic/d meaning/correctness/refuted corrections and actual
empirical provenance stay required. Both papers and Goal remain incomplete.

## Audit

Workspace full unchanged guarded audit passed at 2026-10-07T05:34:36.756182+00:00 with 495 Lean sources and 4717 declaration roots. All 60 new roots use only accepted logical axioms; all 4657 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Four modules/60 public roots are registered. Only four cost rows gain roots/
remaining text; no status or existing runtime flag is promoted. Trusted Stop
independently audits the immutable checkpoint after this turn.

## Following byte allocation bridge

GC byte/word allocation bridge: five modules add 39 roots. Exact eight-byte little-endian stores and whole-owner byte allocation/retirement refine unchanged aligned word effects, with optional bytes retaining initialization/lifetime meaning. SAME actual 64-byte GC malloc/whole allocation, two zero-prefix stores, generation count increment and six lazy guard paths share their current byte heaps. Old control fields are preserved through prefix construction; count+1, collection request, mapped client readiness/records before handoff, at most ten byte events and an actual owned allocation/event run are derived. Old count ownership derives fresh whole-range separation and zero-prefix/borrowed-iterator survival through count writes. NULL stops before error construction and TRUE before collector effects; completed GC_New/native return remains open. Ordinary initial matched byte/word representation, physical fields/ranges, primitive malloc provenance and signed room supply existence. Actual context/layout/global count/list/collector and following header/reference/track/row/destructor/GC_Del, key/alias/dictionary/allocator/library/compiler/ABI/source-binary/machine/full runtime and remaining full-paper obligations remain required. See [NATIVE_GC_BYTE_BRIDGE_REVIEW.md](NATIVE_GC_BYTE_BRIDGE_REVIEW.md). All previous runtime booleans, claim statuses and both paper flags stay unchanged; Goal active.

Following batch audit: Workspace full unchanged guarded audit passed at 2026-10-07T06:00:23.323414+00:00 with 500 Lean sources and 4756 declaration roots. All 39 new roots use only accepted logical axioms; all 4717 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.
