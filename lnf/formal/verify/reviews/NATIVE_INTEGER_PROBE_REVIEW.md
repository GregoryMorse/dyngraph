# Byte-decoded integer entries and complete normal frozen lookup

Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. Four modules/46 public roots.
Initial independently verified immutable Stop checkpoint:
20261007T111933Z-14080b61fe67, commit
14080b61fe67f6298eb15bc332b00fcfee245ab5 (553 sources/5123 roots).
Previous turn: verified progress; all 35 thread/entry roots passed immutable Stop.

## Source and conditional physical profile

This extends the preceding pinned CPython 3.9.25 source reviews, at commit
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847: [set lookup](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c),
[integer comparison](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/longobject.c)
and [integer representation](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/longintrepr.h).
Provenance carries forward NATIVE_LONG_COMPARE_REVIEW.md,
NATIVE_THREAD_ENTRY_RICH_REVIEW.md and the existing literal gate/window/wrapped
advance/termination kernels. Fresh primary-web retrieval failed with a revoked
token during this turn; no fresh retrieval or installed-binary evidence is claimed.

The normal frozen set_lookkey path reads the mask initially and the current
table pointer at each outer round. The already proved window is ten consecutive
slots when its endpoint fits, otherwise one slot. A rich unequal entry restores
the original heap, performs the original stable-return controls including mask
reload, and continues. The outer recurrence retains the existing wrapped
64-bit multiply/add, perturb shift and mask semantics. Actual local arithmetic,
branch/call and machine costs are separate from memory/atomic payload charges.

Physical inputs are ordinary initialized owned byte/word fields and geometry:
normal pointer8/int4/30-bit integer representation, exact integer type distinct
from Unicode, known rich code symbol, positive signed-safe counters, non-null
query/thread, recursion room, no USE_STACKCHECK, current table fields/storage,
tableBits at most 63, and ordinary filled-slots below capacity. Runtime/component/
ceval offsets and installed type/code/global bindings remain conditional.

## Decode values from actual bytes

[NativeLongValueDecode.lean](LNF/NativeLongValueDecode.lean) defines optional
little-endian size/digit decoding and the signed Horner integer value. Initial
normalized integer fields prove successful decoding and equality with the
previous mathematical integer representation. Disjoint stores preserve this
value. Actual long_compare equality is therefore equality of these byte-derived
values. The totalized value is only a ghost outside initialized representation;
executed operands derive successful decoding. Ghost decoding is not an extra
C digit scan and is not substituted for the actual early-exit comparison.

## All entry paths and partial scans

[SourceNativeIntegerProbeEntry.lean](LNF/Reducible/SourceNativeIntegerProbeEntry.lean)
introduces an ordinary initial profile and constructs empty, dummy, cached-hash
miss, identity and matched non-identity rich runs from actual owned entry words.
Signed encode/decode injectivity connects cached words to the integer hash
test. Empty/dummy and active representations retain their exact pointer/cache
words. Matched rich comparison uses the SAME table-loaded pointer, acquired
temporary count, thread-aware normal integer packet and original lookup return
controls. The result/comparison count agrees with pythonSetProbeTest on byte-
decoded values; an arbitrary objectValue or equality-code oracle is unnecessary.

The first type read proves the integer prefix cannot take the second Unicode
test. Its bound is eight word expressions. Combined with rich24+2*digits and
return at most five, the matched entry bound is37+2*digits. Complete atomic/byte
payloads restore the original heap and ownership. Simple branches are bounded
by37, without pretending they execute that many expressions.

[SourceNativeIntegerProbeScan.lean](LNF/Reducible/SourceNativeIntegerProbeScan.lean)
constructs every visited entry internally from the current owned represented
table. Partial scans stop at the first actual found/unused outcome, preserve
the exact position prefix and rich-comparison count, and compose genuine
ordered heap-restoring payloads. There is no completed scan/body/return/cost
input to ordinary existence. List indexing is a ghost view of the physical
slot; no list traversal replaces table access.

## Complete frozen lookup, termination and charges

[SourceNativeIntegerProbeLookup.lean](LNF/Reducible/SourceNativeIntegerProbeLookup.lean)
adds the initial actual mask read and one actual table-pointer read per round,
then the SAME internally constructed partial scans and literal existing advance.
Both source-array and current native-byte-table projections are proved. Ordinary
unused space derives a virgin slot; the existing period argument constructs
termination internally, and its logical run is refined internally into the
actual payload. A refinement helper accepts a logical run, but the public
ordinary lookup existence theorem requires only initial physical data and
the ordinary capacity/space invariant, never a desired completed run/certificate.

For allocated capacity C, every represented completed run has:

- rounds at most13+C;
- visited positions at most10*(13+C);
- rich comparisons at most visited positions;
- visited indices inside the current table, with index+9 below2^64;
- original final byte heap and allocation ownership;
- ordered payload length at most1+rounds+sum of actual visited entry weights.

An active entry's weight is37+2*abs(initial size); empty/dummy weight is37.
This sums actual visited positions, including revisits, and charges no
unvisited suffix. Magnitude digit length remains explicit. It is not a
constant-time integer-key or full machine-runtime theorem. The relaxed current
load remains a distinct atomic interface event with all pointer/field phases.

## Exact boundary and remaining work

This is the normal frozen **lookup** payload. set_add_entry has additional
hash reads and dummy/freeslot tracking; no full add scan is claimed from this
lookup trace. Outer query reference acquisition/retention, existing-key return,
terminal insertion and mutation/resize must compose with an add-specific trace.
Query hash computation, actual placement/membership semantics and graph-key
type binding also remain: graph.py allows general keys, so this conditional
integer profile cannot silently cover every graph execution.

General/Unicode/subclass/reflected/NotImplemented/IsTrue callbacks, errors,
replacement/restart, overflow/USE_STACKCHECK/deallocation/query cleanup,
global atomic/GIL/concurrency/OS-thread/ABI/code/compiler/vendor/source-binary,
arithmetic/control/call/machine/full runtime and augmented finite/GC-created
row integration remain. Prior seed/header/later-stage/root/LCA/sort/snapshot/
transaction/DFS/cache/backend Delta, consistent d, asymptotic arithmetic,
correctness/corrections and empirical gates remain. Both papers are incomplete;
55 reducible and110 irreducible rows remain unfinished, with every status intact.

## Audit

Four modules/46 roots are registered in LNF.lean/Audit.lean. Only the four cost
rows gain appended roots/remaining text. All preceding runtime booleans remain;
five new flags name precisely these conditional payload results. Every previous
proof, manuscript, prototype, tool, checker, toolchain and guard is preserved.
Focused builds passed all new modules; final lookup composed488 dependencies.

Workspace full unchanged guarded audit passed at 2026-10-07T12:05:45.123295+00:00 with 557 Lean sources and 5169 declaration roots. All 46 new public roots use only accepted logical axioms; all 5123 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and every path outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker, hard-quota and source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Independent immutable checkpoint still required.

The periodic immutable snapshot e352810288f6 correctly failed on unregistered
in-progress decoder/entry theorems. That failure is preserved. The repair is
registration of every new public root and the unchanged full checker, followed
by a fresh independent immutable checkpoint. No guard has been weakened.

NEXT: construct add-specific dummy/freeslot/extra-read episodes and bind them
to SAME query-reference ownership, terminal mutation/resize; derive actual
integer hash/placement and graph type inputs, then augmented finite/GC rows
and every remaining reducible-first/full-paper gate. The Goal remains active.


Independent immutable checkpoint 20261007T120654Z-b6d1de05fb41, commit b6d1de05fb4135b58d85db5fa50de3d937e8b8be, passed at 2026-10-07T12:07:01.487939+00:00 with557 sources/5169 roots, atomic capture and every full original checker constraint. All46 new roots are independently confirmed. Previous in-progress unregistered-root failure remains preserved; the current registered state passes unchanged guards. Both paper flags remain false. Trusted Stop captures final turn documentation.


## Add-specific integer probing and selected dummy reuse

Four modules/49 roots in [NATIVE_INTEGER_ADD_PROBE_REVIEW.md](NATIVE_INTEGER_ADD_PROBE_REVIEW.md)
construct actual extra sentinel reads and adding=true rich controls, exact
partial scans and complete normal wrapped add probing. SAME freeslot register
is derived as the LAST visited dummy across rounds; a missing-key insertion
selects that inside-table dummy or the terminating unused slot. Ordinary
current owned integer/table data and unused space derive termination and
all payloads internally. Bounds retain integer digits and visited positions:
13+capacity rounds,10*(13+capacity) positions,1+rounds+sum visited weights.
Dummy reuse derives used+1/fill unchanged and four actual current byte/word
payload events, composing with SAME probe. Signed used increment room follows
from current table owned extent and ordinary count/metadata match. Full outer
query acquisition/retention, existing-key suffix and virgin mutation/resize,
post-write decoder/storage/graph histories and hash/type/runtime/full-paper
gates remain. Prior unused-only kernels and every proof/flag/status stay.

Workspace full unchanged guarded audit passed at 2026-10-07T12:28:47.958603+00:00 with 561 Lean sources and 5218 declaration roots. All 49 new public roots use only accepted logical axioms, including the signed used-room root. All 5169 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and every path outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker, hard-quota and source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Independent immutable checkpoint still required.


## Source attribution correction: pinned add

The freeslot/extra-read add attribution above is retracted. See
[PINNED_INTEGER_ADD_SOURCE_CORRECTION.md](PINNED_INTEGER_ADD_SOURCE_CORRECTION.md)
for fresh immutable primary-source review, kernel target/metadata/read-count
witnesses and four source-flag retractions. The prior variant kernels and
immutable evidence remain preserved. Current pinned entry/scans/query INCREF/
existing return/virgin prefix are constructed separately; the preserved
unused-write/resize model remains applicable. Both papers incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T13:24:25.393509+00:00 with567 Lean sources/5268 declaration roots. All50 new public roots use only accepted logical axioms; all5218 preceding root axiom sets and prior Lean sources remain preserved, except appended imports/audit roots with original byte prefixes intact. Exact six new sources and current source/claim/paper hashes match the report and pinned compiler commit. Only four cost rows gain appended roots/remaining text; other183 rows, metadata and every status remain unchanged. All24 protected inputs and every path outside the allowed proof/bookkeeping set remain unchanged. Inventory/ledgers and original checker, hard-quota and source-stability guards pass. The supplementary comparison verifies exactly the four documented source-flag retractions on primary/kernel evidence, preserving the matched-rich flag and every other preceding Boolean. Both paper flags remain false. Fresh independent immutable checkpoint required.
