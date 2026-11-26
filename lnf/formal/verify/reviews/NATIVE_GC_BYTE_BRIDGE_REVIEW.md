# GC byte allocation, word projection and count/guard prologue

Initial passing immutable checkpoint: 20261007T053626Z-de3ae0382d0e,
commit de3ae0382d0eb663a37e18a88639b126e4bbed60, 495 sources/4717 roots.
The preceding 60-root byte/control batch was independently verified by Stop.
Lean 4.35.0-rc3, compiler commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

## Byte representation and lifetime

NativeByteWordBridge proves exact eight-byte little-endian store/load modulo
2^64, valid aligned word projection, global store refinement and actual owned
word read/store byte realization. Unaligned starts project to None. A store
can change an overlapping unaligned scalar, so the raw all-start projection
is not equated with a word store. Initialized bytes are read explicitly;
missing bytes do not silently read as zero.

NativeByteLifetime invalidates every byte in a whole allocation, deriving
the existing word allocation and retirement effects on that SAME heap.
None represents uninitialized or retired client memory, not physical zeroing
by malloc or free. Fresh whole-owner geometry internally preserves old owned
scalar reads and permits enlarged ownership. Allocation and retirement are
primitive interfaces; installed allocator/library implementation is open.

## SAME allocation, prefix, counter and guard

SourceNativeGCBytePrefix starts from an actual state-dependent malloc64
response and ordinary current byte/word representation. A fresh eight-word
whole owner at GC base supplies the six-word iterator at base+16. Actual
eight-byte stores zero the two prefix words, then derived projection gives
the unchanged word-prefix run. Old owned control fields survive byte
allocation and both stores, including their initialized values and ownership.
The NULL branch changes no client fields and stops before NoMemory construction.

SourceNativeGCByteControlFrame proves aligned client word frames through the
actual four-byte count write. Ordinary initial count/client range separation
and current graph readiness derive readiness on the updated byte projection;
the registry records and allocations retain their source binding. These are
postconditions before collector effects. Scratch ownership is retained;
this theorem does not certify scratch word contents through a collector.

SourceNativeGCBytePrologue constructs prefix then count increment and lazy
guard on their SAME actual heaps. Initial matched representation, allocation
provenance, valid owners, owned initialized control fields, field separation
and count+1<2^31 suffice; no completed result, guard decision, desired frame,
whole history or cost certificate is an existence premise. All actual packets
derive record preservation, current mapped client readiness, count+1 and
the exact requested-collection criterion. Successful packets expose one
actual whole byte allocation followed by the full owned prefix/control event
run. At most ten events are derived: two zero stores and four through eight
count/guard expressions. NULL has zero events. These are source scalar
expression events, not compiled machine loads or timing bounds.

Ordinary old count ownership derives disjointness from the fresh whole GC
range. The actual count/guard phase therefore preserves both zero-prefix
words, the whole eight-word live owner and borrowed iterator ownership.
The proof uses full byte footprints, including all eight bytes of each word.
TRUE remains a collector handoff; it is not an empty collector or a completed
GC_New/native return. Header initialization has not yet run in this packet.

## Provenance and remaining work

The source order is the previously reviewed immutable CPython revision
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847, recorded in
NATIVE_GC_BYTE_CONTROL_REVIEW.md and NATIVE_GC_ITERATOR_REVIEW.md. This batch
adds no installed ABI, structure-offset or source/binary observation.
The finite current Python little-endian/int4/pointer8 observation remains
finite. Actual thread/interpreter/context field resolution, global count
nonnegativity and signed room, global GC list invariants and collector effects
remain required. TRUE must include collecting stores and actual collection
before later header initialization. NULL requires real exception construction.

NEXT: bind actual GC/thread-state context and the selected collector branch;
compose the false-guard byte result with static header initialization,
set INCREF/client fields and tracking, then SAME row and normal/attached early
teardown, iterator zero-DECREF, destructor, untrack, GC_Del and whole release.
Type descriptor/key/global alias histories, debug/tracing/heap types,
dictionary/exception/allocator/library/compiler/ABI/source-binary/machine,
capacity amortization and all remaining full-paper obligations remain open.

## Audit

Five modules/39 public roots are registered. Only four cost rows gain roots
and remaining text; all statuses and preceding runtime booleans are frozen.

Workspace full unchanged guarded audit passed at 2026-10-07T06:00:23.323414+00:00 with 500 Lean sources and 4756 declaration roots. All 39 new roots use only accepted logical axioms; all 4717 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Both papers remain incomplete. Goal active; trusted Stop independently audits
an immutable snapshot after this turn.

## Following header/acquisition composition

GC byte header/acquisition batch: four modules add 24 roots. Generic owned scalar word traces construct actual byte heaps/read-store events with each intermediate aligned word projection and exact event count. The syntactic scalar condition is derived for the body; bulk memset/memcpy realization remains separate. SAME actual GC allocation/count/guard preserves old owned views and branches to pending NULL error construction, pending TRUE collector, or FALSE static header/set INCREF/field initialization on the already owned iterator subview. No second allocation occurs. Ordinary current type/set/control fields, physical byte-range separation, initial readiness, malloc provenance and signed room derive the body. Initialized outcome gives header count one/type, set count+1, iterator fields, client readiness/records, retained whole owner/zero prefix, one whole byte allocation/event run and at most 21 source expression events. Actual requested-collection criterion distinguishes TRUE handoff from initialized fields. GC_TRACK/native return, actual context/layout/global histories/collector/error construction, row/destructor/GC_Del, dictionary/allocator/compiler/ABI/source-binary/machine/full runtime and all remaining full-paper obligations remain required. See [NATIVE_GC_BYTE_ACQUIRE_REVIEW.md](NATIVE_GC_BYTE_ACQUIRE_REVIEW.md). All preceding runtime booleans, row statuses and paper flags stay frozen; Goal active.

Following acquisition audit: Workspace full unchanged guarded audit passed at 2026-10-07T06:13:12.427183+00:00 with 504 Lean sources and 4780 declaration roots. All 24 new roots use only accepted logical axioms; all 4756 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.
