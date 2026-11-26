# Physical GC iterator owner, prefix and list word bodies

Initial verified Stop checkpoint: 20261007T050248Z-4d9afc37f2db,
commit 4d9afc37f2db6a52556d13433972a4bd25df88b5: 486 sources/4606 roots.
Previous turn made verified progress (33 header/dispatch-prefix roots),
independently confirmed by immutable Stop audit. Lean 4.35.0-rc3, commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Reviewed source and scope

Immutable CPython revision: 0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847.
This turn reviewed primary
[pycore_gc.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_gc.h).
The two uintptr GC words precede the object; low prev bits encode flags. A
zero next means untracked. gc_generation threshold/count are int fields.
The previously reviewed primary
[pycore_object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_object.h)
and
[gcmodule.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Modules/gcmodule.c)
supply literal track/untrack pointer writes, zero prefix before generation count
update/possible collection, public untracking guard and GC-base free. No new
installed layout/configuration/vendor/source-binary/machine observation is made.

## Whole allocation and literal zero prefix

NativeGCLayout distinguishes the two-word prefix from prefix+payload whole
owner. The object pointer is GC base+16; subtracting 16 recovers allocator base.
The prefix and client payload are disjoint borrowed views. Two actual owned
stores initialize prefix next/prev to zero, frame arbitrary separated clients
and expose their exact memory run. Whole-owner primitive release removes the
actual allocation and invalidates the borrowed payload; logical invalidation
does not claim physical clearing or complete allocator/GC_Del implementation.

SourceNativeGCIteratorPrefix specializes to the six-word iterator: 48 payload
bytes plus 16 prefix bytes. The signed size guard and total 64 bytes are derived.
Primitive malloc returns a fresh valid whole eight-word GC owner. Actual prefix
stores preserve all old client fields/owners/current readiness and give new
iterator/header ownership by subview; ordinary fresh range provenance derives
protection of the entire allocation. None creates no owner or zero-prefix stores.

This execution is explicitly BEFORE generation count update and possible
collection, not a completed GC_New return. The candidate object address is a
continuation value for the pending phase. Generation int-field bytes, collection
trigger/context/error reads and collector/callback effects remain required;
header initialization is not silently run past them. Earlier six-word client
allocation models remain preserved as scoped projections.

## Literal tracking and untracking

NativeGCTrack reads current generation-head prev and the node's prev before
SET_PREV, then executes actual last-next/node-prev/node-next/head-prev stores.
The node starts untracked with collecting bit clear, and the tail is aligned.
Current initialized live ranges construct every intermediate owned read. Tail
may equal head. Exact stored prefix and nonzero tracked-next are derived under
ordinary head range/protection, with six owned word events. Arbitrary separated
client words are framed. The current generation-head pointer is an execution
context input; global context fetch and GC-list correctness remain to bind.

NativeGCUntrack includes the public current-next read and unchanged already-
untracked branch. The tracked path reads current prev/next, masks the previous
address, stores previous-next, loads and masks next-prev, then stores node-next
zero and masked FINALIZED-only node-prev. Neighbor ranges can alias the SAME
generation head. Initial physical fields/ranges derive all reads on their actual
intermediate heaps, including compound-assignment reads. Any actual run gives
zero next; its owned memory run has one event if already untracked or nine
on tracked unlink. Protected client words survive actual stores. These exact
scalar masked stores are not a certificate of complete global GC-list invariants.

## SAME row whole owner and GC-prefix survival

SourceNativeGCIteratorOwner protects the whole eight-word allocation against
mapped object/table/scratch regions. SAME selected resize/original-pointer
release/call paths derive whole-owner survival and updated whole protection,
including failed add; borrowed-view ownership alone is not substituted for this
membership. Actual pred calls frame every GC-allocation word. Field-next writes
change only the borrowed client fields, so whole finite rows preserve both GC
prefix words and the actual whole owner on normal and failed-add exits.
No final owner/frame/count/result certificate is an ordinary existence premise.

## Remaining and next work

Word event counts expose two allocation-prefix writes, six track events and
one-or-nine public untrack events. They exclude passed global context loads,
debug assertions, int/byte generation updates, allocation/collection/callback/
library/compiler/machine costs; no C<=O(m) or full runtime bound follows.

NEXT: bind generation count/threshold/enabled/collecting int-byte control and
collection effects between prefix and header init. Derive global list and type descriptor survival, then compose SAME eight-word allocation/header/set INCREF/
track/row/normal-set-DECREF versus early-attached teardown/iterator zero-DECREF/
destructor/untrack/GC_Del and whole release. Include yielded-key/global aliases,
tracing/debug/heap-type variants, exception/dictionary/allocator/byte/source-
binary/integer/hash/equality/machine and all remaining full-paper obligations.
Prior later-stage/root/LCA/sort/snapshots/transactions/DFS/cache/backend Delta,
corrected arithmetic/d meaning/correctness/refuted corrections and actual
empirical provenance remain required. All row statuses and previous runtime/
paper flags stay unchanged; neither paper nor the Goal is complete.

## Audit

Workspace full unchanged guarded audit passed at 2026-10-07T05:17:02.257447+00:00 with 491 Lean sources and 4657 declaration roots. All 51 new roots use only accepted logical axioms; all 4606 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Five modules/51 public roots are registered. Only four cost rows gain scoped
roots/remaining text. Trusted Stop independently audits the immutable snapshot.


GC generation-byte/control prefix: four modules add 60 roots. Conditional little-endian byte memory proves exact four-byte scalar store/load, valid initialized byte/word projection and separated client frames. Signed-safe nonnegative C int increment and positive-only decrement expose actual owned byte events. Six lazy GC collection-guard paths use signed count/threshold comparison, repeated threshold read and current error pointer; SAME increment then guard derives count+1, collection-request decision and 4..8 prefix events. TRUE is pending collector handoff. Initial physical fields/ranges and signed increment room are ordinary inputs; global count/context/layout, byte/word allocation bridge, collector/header/track/row/destructor/GC_Del composition and full runtime remain open. Finite current Python observation is little endian, int4/pointer8; it is not universal ABI or actual GC-offset/source-binary evidence. See [NATIVE_GC_BYTE_CONTROL_REVIEW.md](NATIVE_GC_BYTE_CONTROL_REVIEW.md). Prior flags, all claim statuses and both paper flags remain unchanged; Goal active.
