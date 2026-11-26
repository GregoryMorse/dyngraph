# SAME loaded-key reference suffix and following graph call

Initial verified immutable Stop checkpoint 20261007T084127Z-afcbfcc1fc9d,
commit afcbfcc1fc9d8312bbbf5661e19dbd8319dcc5c8: 534 sources/4934 roots.
Previous turn: verified progress; its 23 byte/lifetime client-row roots
independently passed immutable Stop. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Immutable source and interface

The pinned [setiter_iternext source](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
writes position and length, reads the returned key, then increments its
reference count. Exhaustion clears si_set before decrementing the saved set.
The ordinary [reference macros](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/object.h)
read/store the counter and expose deallocator handoff when a decrement reaches
zero. These primary immutable sources were re-read through web tools; no new
installed source/binary/configuration binding or full blob digest is claimed.

The formal scope is the existing aligned eight-byte, non-debug/non-trace
counter/client interface. Ordinary initial owned current counter fields,
positive signed-safe values and physical iterator/client separation are
representation inputs. Global alias/reference accounting and derivation of
signed room remain required.

## The actual loaded pointer determines INCREF

SourceNativeSetIteratorReferenceNext strengthens the existing key-tests/advance
facts to retain the actual active pointer, its initial table read, positivity
and dummy exclusion. Decoding objectValue is not assumed injective; the
physical returned pointer is obtained from that SAME advance, rather than
selected from an arbitrary pointer having the same decoded key.

The augmented next relation reuses actual guard, load and advance runs. Yield
adds the literal current key-counter read/store after the final table read.
Exhaustion adds the saved-set decrement after NULL detachment. Last-reference
handoff is explicit and characterized by old count one. Detached and changed-
size guard projections acquire no key reference. Changed-size exception
construction and last-reference callback execution are still open; these
branches do not certify completed native error/deallocator effects.

Initial counter words survive the actual iterator writes by physical frames,
so the suffix constructor derives the current post-scan reads internally.
No wanted post-scan count, output, reference run or completed next trace is
an existence premise. Actual iterator fields survive the counter suffix.
The original field/body projection is retained before the extra counter
effects; source word-expression counts add exactly two for a counter suffix
and zero for quiet guards. All resulting memory events have byte/lifetime
realization on the same derived intermediate heaps.

## Current graph clients and following pred-add

SourceNativeGraphIteratorReferenceNext derives current graph/client readiness
before external handoff: yielded counter views use ordinary initial physical
client protection; saved-set decrements preserve that set's client fields and
all peer fields. Iterator and current table frames retain the yielded suffix
cursor. No final readiness or cursor certificate is an existence premise.

An ordinary-input constructor performs this next, then constructs the SAME
pred-add request for the decoded returned target on the updated heap. The
yielded key counter is therefore incremented before the method starts. Actual
method allocation/rebuild/retirement frames retain its ownership and count+1,
including partial failed method outcomes. With an initial matched valid byte
heap, the constructor derives the combined represented scan/reference/call
byte-library/lifetime payload and final projection. No supplied phase byte
heap or completed call is needed.

This is one augmented next and following existing client-method step. Full
finite/GC-created row integration is still required. Existing GC-row teardown
theorems retain their earlier interface; integration must consume exhaustion's
set decrement once and avoid repeating it in the old post-row suffix.

## Remaining and next job

NEXT: bind set_add_entry's query pre-INCREF before lookup, branch-specific
DECREF/reference retention, and lookup startkey temporary references on SAME
current heaps; integrate augmented next steps in finite/GC-created rows.
Key hash/equality/type/dictionary and caller yielded-reference histories,
global aliases/count/signed room, callbacks/current thread/GIL/context,
TRUE collector/error construction, ABI/library/allocator/compiler/source-
binary/machine costs and capacity amortization remain open. All earlier
seed/header/later-stage/root/LCA/sort/snapshot/transaction/DFS/cache/backend
Delta, consistent d/arithmetic/correctness/correction/empirical gates remain.
Both papers incomplete; Goal active.

## Audit

Two modules/20 public roots registered. Only four cost rows gain appended
roots/remaining text; other 183 rows, metadata and every status are preserved.
Six precisely scoped runtime flags are added; all preceding booleans remain
unchanged. Both focused guarded builds passed.

Workspace full unchanged guarded audit passed at 2026-10-07T08:57:05.267724+00:00 with 536 Lean sources and 4954 declaration roots. All 20 new public roots use only accepted logical axioms; all 4934 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact two new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


Independent immutable checkpoint 20261007T085927Z-4e52f5b71f0f, commit 4e52f5b71f0ff8b0fdfbbbcaf89bc0f286ed8eaf, passed at 2026-10-07T08:59:34.085276+00:00 with 536 sources/4954 roots, atomic source capture and all full original checker constraints. This confirms all 20 new roots and the rendered ledger; the preceding periodic stale-ledger snapshot remains preserved as failed evidence. Both paper flags remain false. Trusted Stop still captures the final turn documentation.


## SAME query pre-INCREF and graph add branch disposition

Two modules/16 roots place query INCREF before SAME represented add-entry
lookup/client path and derive disposition from the actual stored call.
Existing-key return restores the old count with one DECREF; insertion and
subsequent resize allocation failure retain count+1/ownership and actual
partial writes. Initial counter/range geometry derives post-call reads through
method allocation/rebuild/original retirement; no final reference certificate
is a premise. The SAME call constructs graph source records, all-outcome
binding/refs and normal current graph/client readiness. Initial matched bytes
construct the represented reference/add lifetime payload without a phase heap.
Comparison-error/temporary lookup references and actual hash/equality/type/
dictionary/caller effects remain open, as do augmented finite/GC-created rows,
global histories and native bindings/costs. NEXT: lookup temporary references,
fast paths and restart/error control; integrate rows without duplicate set
exhaustion DECREF. See NATIVE_ADD_KEY_REFERENCE_REVIEW.md. Prior statuses/
booleans preserved; both papers incomplete; Goal active.

Workspace full unchanged guarded audit passed at 2026-10-07T09:18:09.882030+00:00 with 538 Lean sources and 4970 declaration roots. All 16 new public roots use only accepted logical axioms; all 4954 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact two new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
