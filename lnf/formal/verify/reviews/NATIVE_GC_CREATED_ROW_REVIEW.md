# SAME tracked GC creation to actual field/pred-add row

Initial verified immutable Stop checkpoint: 20261007T063140Z-86dee6c6c3be,
commit 86dee6c6c3be439d52e033b0fe01530d30958363, 510 sources/4801 roots.
Previous turn: verified progress, 21 byte/context/tracking roots independently
confirmed by Stop audit. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Whole allocation and ordinary initial state

SourceNativeGraphGCIteratorReferenceFrame carries outgoing count/receiver and
GC-prefix frames through SAME field scans and pred-add calls using the live
eight-word GC owner. The six-word iterator is a borrowed view, so it is not
required to be another allocation. Every normal/failed call retains the whole
owner/protection and frames the actual prefix; partial failed writes remain.

SourceNativeGCIteratorInitial groups the existing ordinary INITIAL graph,
heap/control/type/count/context/head/tail representation, allocator provenance,
signed room and full physical ranges. It contains no completed creation/row,
desired guard, final header/tail/frame/history/output or cost certificate.
Existing constructive byte creation and all-outcome prefix/readiness proofs
are applied to that initial state. This grouping changes no preceding theorem.

## Actual row begins on the derived projection

SourceNativeGraphGCIteratorRow starts the finite current WORD field/pred-add
row from the actual byte creation's aligned projection. Initial current fields
derive its physical cursor; each scan precedes the SAME actual current pred
call, including failed writes. NULL allocation and TRUE collection remain
pending handoffs, start no scan and have no row-failure value. Completed rows
have an explicit normal/failed-add value; pending collector work is not an
exception or a normal completed native return.

All represented packets derive shared source binding/separation. Actual row
outcomes retain whole GC owner/protection, borrowed iterator, birth count one/
type, held set count+1 and positive tracked prefix. Source event projection
includes the failed add. Normal completion derives current readiness.
Creation still exposes its actual byte event prefix; the row retains the
existing owned aligned-word/primitive method interface. This composition does
not assert an entire byte execution of bulk method/callback/library effects.

SourceNativeGraphGCIteratorRowWork derives unchanged graph references and
outgoing source records, normal incoming edge membership, initialized owned
final fields, normal NULL pointer versus attached failed-add pointer, and the
current outgoing receiver on every completed row outcome. Charges follow on
the same actual packet: creation<=29 scalar byte expressions, inspected slots
bounded by original outgoing capacity, next APIs<=outgoing keys+1 and iterator
field expressions<=2*inspections+10*next APIs. Set-method charges are preserved
separately. These counts are not machine timing or a proof capacity<=O(edges).

## Normal exhaustion counter before caller deallocation

SourceNativeGCIteratorExhaustion constructs the normal set-reference decrement
after the actual row has cleared si_set. Current held count+1 and ownership
are derived from that row. Initial positive count/signed room prove the stored
old count, no set deallocator handoff and exactly two count expressions. There
is no additional fabricated NULL-field expression or client lease retirement.
The whole GC allocation remains live with its birth header and tracked link,
and normal current graph readiness is retained before caller iterator DECREF.
This scalar counter body has constructive byte realization on any matching
phase byte heap; a matching full byte row still needs its bulk/lifetime bridge.

The actual early attached path has been derived as current fields, but its
set decrement belongs to the destructor after GC untrack. Caller iterator
zero-DECREF, actual type/destructor loads, invocation and GC_Del/free have not
been certified by the normal exhaustion body. The borrowed iterator view is
never treated as a freeable six-word allocation in these new proofs.

## Remaining / next

The source order is the previously reviewed immutable CPython revision
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847 recorded in the GC/header/reference
reviews. No new installed ABI/layout/binary observation is claimed.

NEXT: derive old type-descriptor and global-view frames through SAME creation
and current row. Bind normal caller iterator zero-DECREF and actual destructor
loads; execute the early attached destructor in its source order, with untrack
before XDECREF, then GC_Del/positive count decrement and whole free. Realize row
bulk memset/memcpy/allocation/retirement/library effects in actual bytes.
Type/yielded-key/global alias/count/list histories, native current-thread/GIL/
layout, TRUE collector/collecting/callback/error effects, debug/tracing/heap
types/dictionary/allocator/library/compiler/ABI/source-binary/machine/full
runtime, capacity amortization and all remaining full-paper obligations stay
open. Both papers remain incomplete; Goal active.

## Audit

Five modules/24 public roots registered. Only four cost rows gain roots and
remaining text; statuses and all preceding runtime booleans remain frozen.

Workspace full unchanged guarded audit passed at 2026-10-07T07:02:14.342339+00:00 with 515 Lean sources and 4825 declaration roots. All 24 new roots use only accepted logical axioms; all 4801 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Trusted Stop independently audits the immutable checkpoint after this turn.


## SAME row descriptor survival and caller prefix

Four modules/19 roots now frame arbitrary initial owned word views through
actual GC creation/tracking and the SAME current word row, including the
initial type/destructor fields. Normal caller prefix restores the old set
count before iterator zero-DECREF/type/destructor reads; early failed-add
retains attached set/count+1 until later destructor untrack. Actual final
header/count/pointer/descriptor/whole GC owner/tracked link and six normal
versus four early scalar expression counts are derived. Constructive scalar
byte realization requires a matching phase heap. Callback invocation,
untrack/attached XDECREF/GC_Del/count/free, full row bulk byte/library effects,
global histories and installed ABI binding remain open. See
NATIVE_GC_DESCRIPTOR_HANDOFF_REVIEW.md. Both papers incomplete; Goal active.

Workspace full unchanged guarded audit passed at 2026-10-07T07:26:53.992041+00:00 with 519 Lean sources and 4844 declaration roots. All 19 new public roots use only accepted logical axioms; all 4825 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
