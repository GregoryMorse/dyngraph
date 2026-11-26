# Current GC tracking context and SAME byte allocation packet

Initial verified immutable Stop checkpoint: 20261007T061409Z-a25a24703f58,
commit a25a24703f58a19585c10b14c055ee7cc6c6e29e, 504 sources/4780 roots.
Previous turn: verified progress, 24 byte/header/set-reference acquisition
roots independently confirmed by Stop audit. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Primary source and representation scope

Reviewed immutable CPython revision 0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847:

- [pycore_object.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_object.h): tracking obtains the current thread, interpreter and stored gc.generation0 pointer, then reads the current tail and updates links. The generation head's prev word has no object flag bits.
- [pycore_gc.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_gc.h): GC state contains three generation head/threshold/count records, then the generation0 pointer; prefix low prev bits are flags.
- [pystate.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/cpython/pystate.h) and [pycore_interp.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_interp.h): the thread's interp pointer selects the interpreter containing GC state.
- [pycore_pystate.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_pystate.h): current-thread selection uses an atomic relaxed load and requires the GIL. That selection is not proved by passing a tstate parameter.
- [gcmodule.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Modules/gcmodule.c): initialization stores the embedded generation-zero head address into generation0. Its preservation through full GC histories remains required.

The physical facade is conditional pointer8/int4: thread interp at +16,
current error at +88, GC generation0 pointer at +96 and generation-zero
count/threshold at +44/+40. Interpreter GC offset stays an explicit layout
input. No new installed offset/ABI/source-binary observation is claimed, and
these formulas do not certify a compiler or current-thread/GIL binding.

## Current fields and literal byte tracking

NativeGCTrackByte derives syntactic scalar membership and constructs actual
bytes for the existing six-expression tracking trace. All intermediate heaps
retain the original aligned word projection; exact six-event count follows.

NativeGCTrackContext reads actual owned initialized thread interp and stored
generation0 pointer words, then derives GC state and loaded head. It exposes
two readonly byte expressions. The embedded generation-head address is not
substituted for the stored pointer; the same resolved GC state supplies the
control-address facade. Atomic thread selection and debug assertions remain
outside this primitive field trace.

SourceNativeGCByteAcquireFrame retains old owned context/head/tail views
through actual allocation/count/header/set INCREF/field stores. Full count
byte and set-reference footprints are initial physical ranges; fresh whole
GC geometry derives separation from every new header/payload store. Actual
later context reads therefore return the original current fields. These are
derived frames, not assumed final context or tail certificates.

SourceNativeGCTrackReady derives mapped graph client readiness from current
node/head/tail range separation and actual link writes. The current tail is
selected by the real head-prev read. Scratch ownership and source records
are retained; global list consistency and whole runtime are not certified.

## Complete selected packet and tracked result

SourceNativeGCByteTrack constructs one SAME malloc64/zero-prefix/count/lazy
guard/header/set-reference/field/context/tracking packet from ordinary initial
client state, initialized control/type/set/context/head words, live tail owner,
malloc provenance, signed room and full physical ranges. No completed history,
wanted guard, final context/tail/header/frame/output/cost result is an existence
premise. Allocation NULL and TRUE collector handoff start no tracking suffix.
The FALSE path reads current context before the literal six tracking events.
Tail=head is allowed. Actual control-address binding uses that SAME resolved
interpreter/GC state.

All packet outcomes derive source-record and byte projection preservation and
at most 29 source scalar expressions: six through ten prologue expressions,
eleven acquisition expressions, two context reads and six tracking events on
the tracked path. NULL has no client effects. TRUE remains a pending collector,
not an empty effect or a completed native return. Counts are expression events,
not compiled machine loads, timing or constant-time library bounds.

Tracked packets have one whole byte allocation and the entire owned byte run.
SourceNativeGCByteTrackPost derives current client readiness, initialized
iterator fields, birth count one/type, held set count+1, whole eight-word owner,
borrowed six-word iterator/client protection and a positive tracked next link.
Head/tail effects are actual writes; payload/header frames follow from fresh
owner geometry and current neighbor separation. No final list/header certificate
is supplied. This is the conditional no-collection static-type primitive path;
full set_iter/PyObject_GC_New/runtime remains incomplete.

## Remaining / next

Compose SAME tracked result with actual current scan/pred-add row and normal
versus attached early set/iterator reference teardown, destructor, untrack,
GC_Del/positive count decrement and whole free. Derive global GC initialization/
list/count/type/key/alias histories, signed room and native current-tstate/GIL/
installed layout binding. TRUE needs real collecting/collection/callback effects;
NULL needs actual error construction. Debug/tracing/heap types, dictionary/
allocator/library/compiler/ABI/source-binary/integer/hash/equality/machine/full
runtime and capacity amortization remain open, together with all later-stage/
root/LCA/sort/snapshots/transactions/backend/corrected arithmetic/correctness/
empirical obligations. Both papers remain incomplete; Goal active.

## Audit

Six modules/21 public roots registered. Only four cost rows gain roots and
remaining text; statuses and all preceding runtime booleans are frozen.

Workspace full unchanged guarded audit passed at 2026-10-07T06:29:25.159359+00:00 with 510 Lean sources and 4801 declaration roots. All 21 new roots use only accepted logical axioms; all 4780 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact six new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Trusted Stop independently audits the immutable checkpoint after this turn.

## Following SAME current word row

GC-created actual row batch: five modules add 24 roots. SAME byte GC creation/header/reference/context/track starts the finite current word scan/pred-add row at its derived aligned projection. Whole eight-word owner and borrowed six-word iterator support counter/receiver/prefix frames without a separate payload allocation. The initial physical-state record contains ordinary initial fields/ranges/readiness/provenance/signed room, with no completed history or wanted output. NULL/TRUE start no row; optional row failure distinguishes pending handoffs. All body outcomes retain source projection/refs/outgoing records, owned final fields/header/held count/positive tracked link; normal incoming membership and NULL pointer versus attached failed pointer are derived. Creation<=29 byte expressions, capacity inspections, keys+1 next APIs and 2*inspections+10*next field expressions follow. Normal exhaustion restores the initial set count with two counter expressions and retains header/whole owner before caller iterator DECREF; its scalar byte realization is conditional on a matching phase heap. Full row bulk byte/library/callback realization, type/key/global aliases, descriptor/caller/destructor/untrack/GC_Del/free, TRUE collector/error/ABI/runtime and all remaining paper obligations remain open. See [NATIVE_GC_CREATED_ROW_REVIEW.md](NATIVE_GC_CREATED_ROW_REVIEW.md). Prior booleans, statuses and paper flags remain frozen; Goal active.

Following row audit: Workspace full unchanged guarded audit passed at 2026-10-07T07:02:14.342339+00:00 with 515 Lean sources and 4825 declaration roots. All 24 new roots use only accepted logical axioms; all 4801 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.
