# SAME client byte/lifetime row and derived normal teardown

Initial verified immutable Stop checkpoint 20261007T081700Z-c6e6b50ebd3b,
commit c6e6b50ebd3b0cecb84029c7ec83e3724d14fd94: 531 sources/4911 roots.
The preceding 27 client-readiness/bulk roots independently passed Stop.
Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Changing owners at the existing byte-library interface

NativeByteLibraryLifetime joins the preceding owned scalar/memset/memcpy
payload interface with actual whole-owner allocation and release. Intermediate
allocation lists change with the actual steps. Concatenation and validity
follow by induction; all scalar and bulk events retain their order. Word
allocation/release construct byte heaps with the same aligned projection.
Invalidation models uninitialized payload and lease retirement, not physical
malloc/free zeroing.

An allocation-failure event is a boundary response tag. Its client payload
does not change before native error construction. The generic tag carries no
standalone allocator correctness claim: the source refinement below obtains
it from the original malloc failure evidence. Native NoMemory/error effects
remain required.

## SAME method choices, allocations and old-table retirement

SourceNativeSetByteLifetime lifts the original set table malloc, resize exit,
all five resize choices, stored mutation prefix, registry call and graph call.
The success branch uses the original returned pointer and actual whole table
owner; rebuild bytes follow actual memory events; exit retires the captured
original heap table, while an embedded original table is retained. No-op,
memory-error, small-copy, shrink and allocated paths share their actual
intermediate heaps. All memset/memcpy operations remain present. Allocation
failure retains the existing partial failed mutation before the boundary tag.

This is the represented client word-payload of the existing method interface.
The original word model omits some native C effects, including key reference
updates, hash/equality/callback and error implementation. Byte refinement does
not fill those omitted effects or certify a complete native call return.

## SAME row from the initial byte heap

SourceNativeGraphIteratorByteLifetime inducts on the original current field/
graph-call row. Each actual iterator scan precedes the SAME actual pred-add
call. The next scan uses the derived byte heap and current owner list. A failed
call stops before another scan, retaining its actual partial client payload.

Actual GC creation contributes one whole byte allocation and its existing
scalar prefix, followed by that SAME row from the internally derived aligned
projection. All original packet outcomes have a byte/lifetime prefix: NULL
stops before error construction, TRUE stops before collector effects, and
tracked creation starts the row. Pending outcomes retain optional failure;
neither pending outcome becomes a completed native error or collector no-op.

The ordinary-input existence theorem invokes the original word-packet
constructor internally, then derives the matching valid byte result. Initial
readiness, physical fields/ranges, primitive allocation provenance, signed
room, source reference and valid registered receiver requests are inputs.
A completed row, output heap or post-row byte certificate is not a premise.
Normal row readiness follows from the SAME constructed packet.

For an actual normal packet, the byte row derives its own valid post-row heap.
Ordinary initial descriptor/count-cover/equal-or-disjoint neighbor geometry
then constructs the selected caller/destructor/GC_Del suffix and whole release.
The resulting lifetime run starts at the initial byte heap and derives final
current client/graph readiness, restored generation/set counts and invalid
borrowed iterator ownership. No supplied phase heap is needed. This uses the
selected destructor interface; numeric callback dispatch remains unbound.

## Remaining and next job

NEXT: derive actual yielded-key/key INCREF and hash/equality/refcount effects
in the SAME iterator/method paths, then bind the loaded numeric callback and
native current-thread/interpreter selection. Global alias/count/type/list/
signed-room histories, TRUE collector/collecting/error construction, GIL/
context/layout/ABI, debug/tracing/heap types, dictionary, installed library/
allocator/compiler/source-binary, machine costs and capacity amortization
remain. Prior seed/header/later-stage/root/LCA/sort/snapshot/transaction/DFS/
cache/backend Delta, consistent d/asymptotic arithmetic/correctness/
refuted-correction and empirical gates remain unfinished.

Both papers remain incomplete; the Goal stays active. Existing runtime
booleans and all claim statuses are preserved.

## Audit

Three modules/23 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows and top metadata stay unchanged. Six
precisely scoped runtime flags are added; preceding booleans stay frozen.
The earlier periodic immutable capture caught an indexed-binder error before
the final fix. The corrected row module passed its focused guarded build.

Workspace full unchanged guarded audit passed at 2026-10-07T08:39:37.214098+00:00 with 534 Lean sources and 4934 declaration roots. All 23 new public roots use only accepted logical axioms; all 4911 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact three new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. The corrected indexed-binder proof passed this full audit. Trusted Stop independently audits the immutable checkpoint after this turn.


## SAME loaded-key reference suffix and following graph call

Two modules/20 roots derive the physical returned pointer from SAME table
scan/field paths, then actual key INCREF; exhaustion clears si_set before
saved-set DECREF and exposes last-reference handoff iff count=1. Initial owned
counter words/signed room/ranges derive post-scan reads; no final reference
certificate is an input. Iterator fields, current graph/client readiness
before handoff and yielded suffix cursor survive. Counter suffixes add two
source word expressions. An ordinary-input constructor starts SAME pred-add
on that updated heap and derives yielded count/ownership through all method
owner changes/partial failures. Initial matched bytes realize the represented
next/reference/call payload without a phase-heap premise. Full finite/GC-created
row integration, native error/deallocator implementation, add-entry/lookup
references, key hash/equality/type/dictionary/caller/global alias/count histories
and native bindings/costs remain open. NEXT: query pre-INCREF, branch DECREF/
retention and lookup temporary references; integrate rows without a duplicate
exhaustion decrement. See NATIVE_ITERATOR_KEY_REFERENCE_REVIEW.md. All preceding
statuses/booleans preserved; both papers incomplete; Goal active.

Workspace full unchanged guarded audit passed at 2026-10-07T08:57:05.267724+00:00 with 536 Lean sources and 4954 declaration roots. All 20 new public roots use only accepted logical axioms; all 4934 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact two new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
