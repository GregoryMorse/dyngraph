# SAME GC-created row to actual caller deallocator loads

Initial verified immutable checkpoint: 20261007T070552Z-9b22baa82013,
commit 9b22baa820137ec1b8afb58711df34ec6a4eed05, 515 sources/4825 roots.
Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. The preceding setup command exited
zero for SourceRehangTrace. Its subsequent immutable Stop audit found nine
unregistered theorem roots in three already focused-verified modules. This
batch registers their ten public declarations and adds the caller bridge.

## Initial views survive actual creation and method bodies

SourceNativeRegistryViewFrame carries arbitrary old owned word views through
actual registry calls and the SAME chronological word iterator row. Its inputs
are ordinary object/table/scratch range separation, ownership and positive
view size. Actual current allocation geometry derives replacement-table
separation after a resize; unchanged peer records preserve their footprints.
The proof does not assume the final view frame or final descriptor field.

SourceNativeGCIteratorViewFrame carries these views from the SAME byte GC
allocation/count/header/reference/context/tracking into the current word row.
Actual interpreter/generation-head reads and the current old tail are framed
through acquisition, then literal track writes. Count/view and old head/tail/
view separation are initial physical geometry. Fresh whole allocation derives
iterator/view separation. Borrowed views need no separate live allocation.
This frames an initialized type prefix and any similarly protected old view;
it does not establish all global list, count, type or alias histories.

## Caller decrement follows the source row

SourceNativeGraphGCIteratorHandoff groups four ordinary initial descriptor
inputs: the actual destructor word at type+48, client protection of its owned
22-word prefix, and old tracking head/tail separation. Existing initial state
supplies type ownership/count separation. Every actual completed GC-created
row derives the retained type prefix and field, plus disjoint iterator header.
No completed creation/row or final load certificate is an existence premise:
the proof applies to any actual row and the earlier constructive row theorem
provides that execution from ordinary initial inputs.

The normal caller prefix first executes the proved two-expression set-counter
release after the row clears si_set. That release preserves the descriptor;
then iterator count one is read and decremented to zero, followed by actual
owned ob_type and tp_dealloc reads. The early failed-add prefix executes that
same iterator zero-decrement and two loads directly, retaining the attached
set pointer and held count+1. It does not perform the attached XDECREF before
the required destructor untrack.

Both actual prefixes derive iterator count zero/type, set count (old positive
count normally, old count+1 early), NULL versus attached pointer, the unchanged
destructor field, live whole eight-word GC allocation, protected client ranges
and positive tracked link. These prefixes have six normal versus four early
source scalar expressions. SourceNativeDeallocatorBytePrefix and the caller
bridge construct actual ordered scalar byte runs with the same intermediate
word projections on any matching phase byte heap. The complete row still has
bulk/lifetime/library effects whose byte realization remains open.

## Scope and next substantive proof job

Source order is the immutable CPython revision
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847 reviewed in the preceding header,
reference and GC reports. This is before callback invocation: a loaded numeric
destructor pointer is not an installed function-address or ABI proof.
No allocation is retired by these prefixes. Whole eight-word GC ownership
remains live; the borrowed six-word iterator is never freed independently.

NEXT: bind actual loaded type/destructor to invocation and derive the SAME
normal/early destructor sequence: untrack first, conditional attached set
XDECREF second, then GC_Del positive four-byte count decrement and whole free.
Current neighbor/list histories, yielded-key/type/global alias/count histories,
full row bulk byte/lifetime/library realization, TRUE collector/collecting/
callback/error construction, current-thread/GIL/layout, debug/tracing/heap
types/dictionaries/allocator/compiler/ABI/source-binary/machine/full runtime
and capacity amortization remain. All seed/header, later stages, root/LCA/
sort/snapshots/transactions/backend Delta, consistent d/asymptotic arithmetic,
correctness/correction and empirical obligations remain as previously listed.
Both papers are incomplete; the Goal remains active.

## Audit

Four modules/19 public roots registered. Only four cost rows gain appended
roots/remaining text; all other 183 rows and every status stay unchanged.
Five precisely scoped runtime flags are added; every preceding Boolean is
preserved. The original toolchain, papers, prototypes, witnesses and checker
are preserved.

Workspace full unchanged guarded audit passed at 2026-10-07T07:26:53.992041+00:00 with 519 Lean sources and 4844 declaration roots. All 19 new public roots use only accepted logical axioms; all 4825 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.


## SAME caller to literal untrack and conditional XDECREF

Three modules/16 roots derive actual current node/head/tail fields from fresh
zero-prefix tracking, preserve them through SAME word row/caller and construct
public untrack from ordinary initial equal-or-disjoint neighbor geometry.
Literal selected setiter_dealloc body untracks before reading si_set and its
conditional DECREF: normal skips NULL, early restores old positive set count
once. Iterator zero/type, zero tracking link and whole GC owner survive.
Tracked untrack has nine expressions, body ten normal/twelve early; caller
plus selected body has sixteen scalar byte expressions on a matching phase
heap. Numeric callback/ABI binding, GC_Del/count/free, global histories and
full bulk/library row bytes remain open. See NATIVE_GC_UNTRACK_XDECREF_REVIEW.md.
All previous statuses/booleans preserved; both papers incomplete; Goal active.

Workspace full unchanged guarded audit passed at 2026-10-07T07:41:32.302439+00:00 with 522 Lean sources and 4860 declaration roots. All 16 new public roots use only accepted logical axioms; all 4844 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact three new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
