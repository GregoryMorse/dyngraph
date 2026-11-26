# SAME iterator row, caller, untrack and conditional XDECREF

Initial verified immutable Stop checkpoint 20261007T072833Z-cc2c4334106b,
commit cc2c4334106b353abfb5eb5322d78c68921a9a5e: 519 sources/4844 roots.
Previous turn: verified progress; its 19 roots independently passed Stop.
Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Actual link fields are derived

SourceNativeGCTrackedNeighbors derives the current GC next/previous and the
head's previous word from actual tracking. The incoming fresh prefix is zero;
actual head/tail/context reads select the original head and last. Fresh whole
allocation derives their separation from the new node. Ordinary ownership
and validity derive bounded aligned pointers, so actual stores produce
node.next=head, node.prev=last and head.prev=the fresh GC base. Both head and
last keep owned views. No final neighbor/track result is supplied as an input.

Those SAME link fields and owned views survive the actual word scan/pred-add
row using current method allocation geometry. Client/head/tail separation is
updated internally after replacement tables. The caller's actual set/iterator
counter stores preserve the node prefix and head previous word from those
ranges. Thus its unlink neighbors are the actual current owned head and last.
The public untrack existence proof needs only ordinary INITIAL last=head or
disjoint head/tail geometry; it allows head=tail for an empty list. It does not
assume a completed unlink or a final neighbor certificate. Complete global GC
list initialization/reciprocity histories remain a separate required proof.

NativeGCUntrackByte proves the 64-bit previous-address mask returns a bounded
four-byte-aligned pointer, and constructs actual scalar byte untrack runs.
The public untracked path has one expression; these SAME tracked caller paths
have nine expressions. All intermediate reads are owned/current and all
masked stores have their existing literal word semantics.

## Literal destructor body follows untrack

SourceNativeGCIteratorDestructorPrefix defines and constructs the literal
setiter_dealloc prefix after a SAME row/caller: untrack first, then an actual
owned si_set read, then conditional set DECREF. The untrack client frames are
derived from the actual node/head/last reads and ordinary protected geometry.
They retain the iterator field and current outgoing set counter, including
all failed-add row writes already represented by the earlier method body.

Normal NULL reads skip DECREF because exhaustion already restored the old
positive set count before the caller. Early attached failure reads its actual
set pointer and decrements the held count+1 exactly once, deriving no set
zero/deallocator handoff from the old positive count and signed room. Every
actual represented prefix restores old set count, retains iterator count zero/
type and the whole eight-word GC owner, and derives the node's zero next link.
The borrowed six-word iterator has no separate allocation or free.

The tracked destructor prefix has ten normal/twelve early source scalar
expressions. With the preceding caller prefix (six normal/four early), actual
ordered scalar byte realization has exactly sixteen expressions on any byte
heap matching the post-row word projection. This provides every intermediate
byte/word projection for that suffix; it does not realize the row's bulk
memcpy/memset/library/allocation/callback effects.

## Invocation and later teardown remain required

The source order is the preceding reviews' immutable CPython revision
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847. This proof constructs the literal
setiter_dealloc body when that source callback is selected. A loaded numeric
destructor pointer still needs source function-address/installed ABI binding;
this is not a universal invocation claim for an arbitrary numeric pointer.
No callback result/frame certificate, collector no-op, retirement or physical
free is an existence premise or a replacement for required execution.

NEXT: bind the loaded callback, frame actual generation count bytes through
SAME creation/row/caller/body from initial control-view geometry, and compose
GC_Del's current tracked-state check, positive four-byte count decrement and
whole GC free. Complete row bulk byte/lifetime/library effects, global
list/key/type/count/alias/signed-room histories, TRUE collector/collecting/
error construction, current-thread/GIL/layout, debug/tracing/heap types,
dictionary/allocator/compiler/ABI/source-binary/machine/full runtime and
capacity amortization remain. All seed/header and later-stage/root/LCA/sort/
snapshots/transactions/DFS/cache/backend Delta, consistent d/asymptotic
arithmetic/correctness/refuted-correction and empirical gates remain open as
previously documented. Both papers remain incomplete; Goal active.

## Audit

Three modules/16 public roots are registered. Only four cost rows gain
appended roots/remaining text; every row status and the other 183 rows remain
unchanged. Five scoped runtime flags are added; preceding booleans are frozen.

Workspace full unchanged guarded audit passed at 2026-10-07T07:41:32.302439+00:00 with 522 Lean sources and 4860 declaration roots. All 16 new public roots use only accepted logical axioms; all 4844 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact three new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## SAME generation count bytes and whole GC lifetime release

Five modules/24 roots recover partial four-byte fields from initialized aligned
word projections. Ordinary initial generation-count cover derives updated
count+1 from actual GC prologue and frames it through SAME creation/word row/
caller/selected destructor. Current zero tracking link and whole owner derive
GC_Del's positive count decrement and one whole byte lifetime release, restoring
old generation/set counts and invalidating the borrowed iterator. The scalar
suffix has twenty expressions plus one release from a matching post-row byte
heap. Numeric callback/current-thread/ABI binding, normal full-client readiness,
whole-row bulk/library bytes, global histories and physical allocator/machine
costs remain open. See NATIVE_GC_COUNT_FREE_REVIEW.md. All prior statuses and
booleans preserved; both papers incomplete; Goal active.

Workspace full unchanged guarded audit passed at 2026-10-07T07:58:15.275306+00:00 with 527 Lean sources and 4884 declaration roots. All 24 new public roots use only accepted logical axioms; all 4860 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
