# SAME normal client readiness and bulk byte payload refinement

Initial verified immutable Stop checkpoint 20261007T075934Z-afea0227d6fd,
commit afea0227d6fdc0f82a111f5d166e246b534e69fd: 527 sources/4884 roots.
Previous turn: verified progress; its 24 roots independently passed Stop.
Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## All current mapped clients survive the normal scalar suffix

SourceNativeGCIteratorClientReady proves current client preservation through
reference-counter stores protected from all mapped objects/tables, actual
zero-DECREF/type/destructor loads, and literal untrack. Unlink neighbor frames
are selected from actual current node reads, not final frame certificates.
The selected destructor preserves the resulting current client state; its
conditional set-counter step uses the existing selected-set field theorem.

On a SAME normal GC-created word row, earlier results derive initial suffix
readiness from the actual exhaustion. Whole GC protection derives iterator
counter separation from every current client. Actual current head/tail words,
ownership and protection come from that SAME creation/row/caller. Thus both
normal caller and selected destructor derive complete NativeGraphClientReady:
all mapped object/current-table data, metadata/count matches, ranges, allocation
and heap validity, scratch ownership, graph readiness and source binding.
This does not assert that a failed method has full graph readiness.

SourceNativeGCIteratorFreeReady retains every live client owner after actual
GC_Del count writes and whole allocation release. Initial count-cover geometry
and actual method-derived table separation produce the current four-byte count
protection. The actual whole GC owner is disjoint from retained object/table/
scratch views; current external table owners remain in the retired allocation
list. Normal final graph/client readiness and binding follow, not an assumed
final ready-state certificate.

The constructive normal teardown theorem builds caller, selected destructor,
scalar byte suffix, GC_Del and final readiness from a normal actual row and
ordinary INITIAL descriptor/count-cover/neighbor representation. On a valid
matching post-row phase byte heap it derives the twenty-expression ordered
byte run, one whole release, restored generation/set counts and invalid borrowed
iterator ownership. No completed caller/destructor/free or final readiness is
an existence premise. Numeric callback/thread/ABI binding remains separate.

## Bulk operations participate in the byte payload

NativeByteBulkMemory defines original-extent byte zero-memset and disjoint
memcpy payloads. Zero-memset writes all bytes of its extent; memcpy preserves
the original source snapshot at every destination byte. Global aligned-word
projection proves exactly the existing word memset/memcpy effects. Initialized
and uninitialized byte locations keep their explicit option semantics; no
partial word default is treated as an initialized observation. Valid byte
heaps are preserved.

NativeByteLibraryRefinement maps every owned word read/store/memset/memcpy
event to an ordered byte event. Scalar operations use the preceding actual
owned-byte read/store proofs. Bulk events retain source/destination pointers,
original extents, live ownership, equal sizes and disjoint-copy requirements.
Each step constructs the next byte heap with the same intermediate word
projection. Induction realizes every existing owned word memory run in that
byte-library payload interface and preserves byte validity. No bulk event is
filtered out, and no implementation loop replaces a memcpy or memset call.

These are primitive/library-interface payload effects, not an installed
external library function or compiled-machine correctness/cost proof. Source
resize paths interleave changing allocation owners, body memory effects and
retirement; their complete byte/lifetime/actual-call composition is next.
The generic run theorem does not yet assert a complete actual graph byte row.

## Remaining scope and next substantive job

NEXT: compose SAME actual set method malloc/resize/body/retirement and graph
field/call rows in the total byte-library interface, carrying current owners
and every bulk event. Bind loaded numeric callback and native current-thread/
interpreter selection. Global alias/key/type/GC-list/count/signed-room histories,
TRUE collector/collecting/error construction, debug/tracing/heap types,
dictionary/library/allocator/compiler/ABI/source-binary/machine/full runtime
and capacity amortization remain. Prior actual seed/header/later-stage/root/
LCA/sort/snapshots/transactions/DFS/cache/backend Delta, consistent d/asymptotic
arithmetic/correctness/refuted-correction and empirical gates remain unfinished.
Both papers remain incomplete; Goal active.

## Audit

Four modules/27 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows, metadata and every status are preserved.
Five precisely scoped runtime flags are added; preceding booleans stay frozen.

Workspace full unchanged guarded audit passed at 2026-10-07T08:15:27.041868+00:00 with 531 Lean sources and 4911 declaration roots. All 27 new public roots use only accepted logical axioms; all 4884 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## SAME byte/lifetime client row from initial inputs

Three modules/23 roots join actual malloc/rebuild/original-table retirement,
all bulk payload events and SAME iterator field/graph calls on changing current
byte heaps/owners. Actual GC creation starts that row from the initial byte
heap; ordinary-input existence constructs the original word packet internally
and derives its valid byte result. NULL and TRUE remain pending error/collector
handoffs. Normal selected scalar caller/destructor/GC_Del/whole release now
uses an internally derived row heap, with no supplied phase heap, and derives
current client/graph readiness, restored counters and invalid borrowed iterator.
Scope is the existing represented client payload interface. Actual yielded-key/
key reference/hash/equality/callback/dictionary/error/collector effects and
numeric callback/thread/library/allocator/compiler/ABI/source-binary/machine
binding remain open. NEXT: derive those key/reference and lookup effects in
SAME paths, then callback/current-thread binding and all remaining paper gates.
See NATIVE_BYTE_CLIENT_ROW_REVIEW.md. All prior statuses/booleans preserved;
both papers incomplete; Goal active.

The following batch closes the represented method/row byte-lifetime
composition and supplied phase-heap gap described above; external native
effects/bindings remain open.

Workspace full unchanged guarded audit passed at 2026-10-07T08:39:37.214098+00:00 with 534 Lean sources and 4934 declaration roots. All 23 new public roots use only accepted logical axioms; all 4911 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact three new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. The corrected indexed-binder proof passed this full audit. Trusted Stop independently audits the immutable checkpoint after this turn.
