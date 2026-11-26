# GC byte prologue to owned header and set-reference acquisition

Initial verified immutable Stop checkpoint: 20261007T060123Z-edd7a56e5ff4,
commit edd7a56e5ff44206be0286b5b4af6c14d4346747, 500 sources/4756 roots.
Previous turn: verified progress, 39 byte-allocation/prologue roots confirmed
by independent Stop audit. Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4.

## Scalar byte refinement

NativeScalarByteRefinement constructs actual byte heaps for existing owned
scalar word reads/stores. Every intermediate heap has the SAME aligned word
projection as the original trace. Initialized reads and ownership are retained
and scalar expression event count is exact. Syntactic scalar membership is
required; bulk memset/memcpy events do not get empty byte implementations.
The acquisition body derives that syntactic property internally. This is
primitive memory-effect realization, not a compiler/library/machine theorem.

## Existing allocation and current fields

SourceNativeGCBytePrologueFrame derives old owned-view survival through the
actual malloc64/zero-prefix/count/guard prefix when their entire byte footprints
are separated from the four-byte count. Type flags and the set reference count
therefore remain current fields, rather than supplied desired postconditions.
Freshness and whole GC allocation protection follow from the actual allocation
trace. All frames stop before error construction or collector effects.

SourceNativeSetIteratorOwnedAcquire constructs static header initialization,
one set INCREF, then literal iterator fields on an already owned iterator view.
There is no second six-word allocation. Type-pointer store precedes owned
tp_flags read/HEAPTYPE test and birth count one; the set count read/increment
precedes si_set and the two actual used-field expression reads. Every body
derives current client readiness, header/iterator words, set count+1 and an
eleven-event owned word trace. The generic bridge constructs its actual byte
run and updated byte projection. Separated views are framed by the same body.

## Actual guard selects the continuation

SourceNativeGCByteAcquire composes that body with the SAME byte prologue.
An actual malloc NULL produces allocationError and stops before NoMemory.
An actual TRUE guard produces collectorHandoff and stops before collecting
stores or callbacks. An actual FALSE guard continues through header/set INCREF/
fields and produces fieldsInitialized. The requested-collection criterion is
derived for both successful branches, and no header continuation is allowed
for the collector branch. No collector is replaced by an empty effect.

Existence uses ordinary initial graph/client readiness, matched byte/word
representation, owned initialized control/type/set fields, full byte-range
separation, state-dependent malloc provenance and signed increment room.
The desired guard, final header/fields, readiness/frame/cost result or completed
history is not an existence premise. Each actual packet retains current
client readiness/records and matching byte projection before its pending
handoff or tracking step. At most 21 source scalar expression events are
derived: the successful prologue's six through ten plus eleven acquisition
events; NULL has none. These are not machine loads or timing bounds.

The initialized packet has one whole byte allocation followed by the entire
owned byte event run. Old generation-count ownership derives disjointness
from the fresh GC range; actual acquisition stores preserve its two zero
prefix words, whole eight-word live owner, borrowed six-word iterator and
client protection. Header count one/type and set count+1 are derived on the
same actual final byte projection. The initialized outcome remains before
GC_TRACK/native return, not a completed set_iter or PyObject_GC_New proof.

## Scope, remaining work and next job

Source order and layout use the previously reviewed immutable CPython revision
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847 recorded in the preceding GC/header
reviews. This batch claims no new installed ABI/offset/source-binary evidence.
The static header path is conditional non-debug/non-trace/non-tracemalloc.
Signed room and initial positive set/global count fields still need complete
birth/alias/free/collection histories. NULL exception construction and TRUE
collector/collecting effects remain required, with actual context and global
GC list invariants. The finite int4/pointer8 observation remains finite.

NEXT: bind the actual generation-head/tail context and compose GC_TRACK with
this SAME false-guard byte header/reference/field packet, then actual row and
normal/attached early teardown, iterator DECREF/destructor/untrack/GC_Del/free.
Complete TRUE collection, error construction, type/key/global alias histories,
debug/tracing/heap types, dictionary/allocator/library/compiler/ABI/source-binary/
machine/full runtime, capacity amortization and all remaining full-paper
obligations. Both papers and Goal remain incomplete.

## Audit

Four modules/24 public roots registered. Only four cost rows gain roots and
remaining text; statuses and all preceding runtime booleans remain unchanged.

Workspace full unchanged guarded audit passed at 2026-10-07T06:13:12.427183+00:00 with 504 Lean sources and 4780 declaration roots. All 24 new roots use only accepted logical axioms; all 4756 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.

Trusted Stop independently audits an immutable snapshot after this turn.

## Following context and tracking composition

GC byte context/tracking batch: six modules add 21 roots. Actual owned scalar tracking traces construct bytes for all six expressions. Current tstate->interp and stored gc.generation0 pointer reads precede links; the loaded head is used, with explicit interpreter GC layout offset. Old context/head/tail fields survive SAME allocation/count/header/set-reference/field stores from initial owned fields and full range separation. Ordinary initial state constructs the selected full packet; NULL/TRUE have no tracking suffix. All outcomes retain records/byte projection and at most 29 source expression events; tracked outcome derives one whole byte allocation/event run, birth header/fields/held set count, client readiness, whole owner/client protection and positive tracked link, allowing head=tail. Current neighbor/client separation is physical input, with post-frames derived internally. Conditional field layout does not prove installed ABI/current-tstate atomic/GIL/global list/type/key/alias histories. Actual row/destructor/untrack/GC_Del/free, TRUE collector/error effects and full-paper/runtime obligations remain required. See [NATIVE_GC_BYTE_TRACK_REVIEW.md](NATIVE_GC_BYTE_TRACK_REVIEW.md). Prior booleans, row statuses and both paper flags stay frozen; Goal active.

Following tracking audit: Workspace full unchanged guarded audit passed at 2026-10-07T06:29:25.159359+00:00 with 510 Lean sources and 4801 declaration roots. All 21 new roots use only accepted logical axioms; all 4780 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact six new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.
