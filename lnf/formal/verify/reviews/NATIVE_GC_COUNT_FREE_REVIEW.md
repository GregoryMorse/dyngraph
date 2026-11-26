# SAME generation-count bytes and whole GC lifetime release

Initial verified immutable Stop checkpoint 20261007T074233Z-050211aa726b,
commit 050211aa726bc498553bd0c63064de389a543122: 522 sources/4860 roots.
Previous turn: verified progress; its 16 roots independently passed Stop.
Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Four-byte fields survive through their initialized word cover

NativeBytePartialWord proves initialized little-endian loads determine every
component byte. Existing initialized bytes remain initialized after an actual
store; a complete load then exists. Equality of aligned eight-byte projections
with valid byte heaps derives pointwise byte equality and subfield read frames.
This covers a four-byte field in either half of a word without replacing its
four-byte C int access by an eight-byte store or assuming a final byte value.

SourceNativeGCCountWordView uses ordinary INITIAL initialized one-word cover,
ownership, count-within-cover bounds and client protection. The initial word
can include adjacent control bytes; ownership derives eight-byte alignment.
The actual GC prologue increments the four-byte count and derives its new
value count+1. Old initialized cover bytes survive fresh allocation/zeroing,
and the actual int store derives an initialized current cover word. SAME
header/set-reference/field and tracking stores frame that new word from
ordinary reference/head/tail/fresh-node range geometry. Valid byte heaps and
word correspondence recover the actual count read after those phases.

SourceNativeGCCountWordFrame carries the cover through the SAME chronological
word scan/pred-add row, caller decrement and selected destructor body. Actual
replacement-table geometry preserves client protection. Initial head/tail/
cover separation, derived whole-node separation and actual current unlink
neighbors supply the destructor frame. Final count+1 is recovered from its
matching byte projection and the earlier derived creation bytes; it is not a
final count certificate supplied to an existence theorem.

## GC_Del reads the derived count and retires the whole owner

The immutable [CPython GC_Del source](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Modules/gcmodule.c)
was reread at lines 2181--2194. It tests tracking, obtains current thread/
interpreter GC state, decrements generation-zero count only if positive, and
passes the GC base to PyObject_FREE. The selected iterator body has already
untracked the node, so its literal tracked-state test skips the removal branch.
Current-thread/interpreter selection and physical allocator binding remain
required beyond the passed address/primitive interface.

NativeGCDeleteByte models that untracked branch with the actual owned next
word read, positive-only four-byte count read/read/store, then whole-owner
byte lifetime release. Zero-count and positive-count branches have two/four
scalar expressions. It derives the decremented count, word frames, retired
allocation list and invalid borrowed payload ownership. Lifetime invalidation
models inaccessible allocation bytes; it is not a claim that physical free
zeroes bytes or a constant-time allocator implementation.

SourceNativeGraphGCIteratorFree applies that body to the SAME row/caller/
selected destructor. Its zero tracking read, live whole eight-word allocation,
current signed-safe count+1 and count/free/client range separation are all
derived. The resulting generation count equals the old initial count; the
outgoing set counter also retains its old positive count. Release removes the
whole owner and invalidates the borrowed six-word iterator. No second or
borrowed-payload free is fabricated.

On any valid byte heap matching the post-row word projection, the actual
caller/selected-destructor scalar suffix constructs intermediate byte heaps;
its sixteen expressions are followed by four GC_Del expressions and one whole
byte release. The combined twenty-expression owned byte run and final release
share heaps in source order and restore both counters. This is a suffix proof,
not the entire row's bulk/library byte execution.

## Remaining scope and next job

Numeric callback/source-function binding and the later current-thread/GIL/
interpreter/context fetch need proofs; this development certifies the selected
literal destructor/GC_Del bodies on the passed physical interface. Full normal
client readiness through caller/destructor/free, complete row bulk memset/
memcpy/library/allocation/retirement bytes, global key/type/alias/GC-list/count/
signed-room histories, TRUE collector/collecting/error construction, debug/
tracing/heap types/dictionary/allocator/compiler/ABI/source-binary/machine/full
runtime and capacity amortization remain. No native call return or universal
runtime claim is promoted. Prior mathematical/seed/header/later-stage/root/
LCA/sort/snapshot/transaction/DFS/cache/backend Delta/consistent d/arithmetic/
correctness/refuted-correction and empirical gates remain unfinished.

NEXT: bind actual loaded callback and GC_Del context selection, derive normal
whole-client readiness through the SAME suffix, and realize the complete row
bulk/library byte effects. Continue global histories and all full-paper gates,
reducible first. Both papers remain incomplete; Goal active.

## Audit

Five modules/24 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows, metadata and every status are frozen.
Five scoped runtime flags are added; all preceding booleans are preserved.

Workspace full unchanged guarded audit passed at 2026-10-07T07:58:15.275306+00:00 with 527 Lean sources and 4884 declaration roots. All 24 new public roots use only accepted logical axioms; all 4860 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## SAME normal readiness and bulk byte payloads

Four modules/27 roots derive complete current normal client readiness through
SAME caller/selected destructor/GC_Del/whole release. Constructive normal suffix
needs no completed teardown/final ready certificate. Byte zero-memset and
memcpy payloads globally refine the word effects; every owned word read/store/
memset/memcpy run has ordered byte-library realization with all events retained.
Actual method allocation/retirement/call composition into a full byte row,
callback/thread/ABI and installed library/compiler binding, global histories
and machine costs remain open. See NATIVE_GC_CLIENT_BULK_REVIEW.md. All preceding
statuses/booleans preserved; both papers incomplete; Goal active.

Workspace full unchanged guarded audit passed at 2026-10-07T08:15:27.041868+00:00 with 531 Lean sources and 4911 declaration roots. All 27 new public roots use only accepted logical axioms; all 4884 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
