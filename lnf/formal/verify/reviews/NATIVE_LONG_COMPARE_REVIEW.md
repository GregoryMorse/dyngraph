# Integer comparison body after temporary acquisition

Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. Three new modules/37 public roots.
Initial independently verified immutable checkpoint:
20261007T100704Z-b4c12193c277, commit
b4c12193c277028548e78c86316e4a1624874c10 (541 sources/5009 roots).

## Primary source and conditional profile

The pinned CPython body first subtracts signed object sizes. Equal sizes
trigger a descending digit-pair scan with early exit on the first nonzero
signed digit difference; the left object's sign then adjusts that difference.
It returns this actual difference. The adjacent rich comparator checks operand
types, handles pointer identity and invokes the Boolean-return macro. That
wrapper is still unfinished.
See [long_compare and long_richcompare](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/longobject.c#L2869).

The observed interpreter uses 30-bit digits stored in uint32_t. Ordinary
normalized operands have a nonzero highest digit and signed size giving the
digit count/sign. The maximum allocation length used here follows
MAX_LONG_DIGITS. See [digit representation](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/longintrepr.h#L38)
and [allocation length guard](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/longobject.c#L227).

The physical profile remains conditional: ordinary non-debug 64-bit object
headers, signed size at byte offset 16, digits at offset 24, little-endian
encoding and no external mutation during this body. Installed ABI/layout,
type symbols, slot resolution, vendor patches and source-to-binary/compiler
bindings are open. Paired C expression operands are unsequenced; the trace
chooses the legal left-before-right read schedule. Both reads preserve the
heap, so their order does not affect the arithmetic or expression count.

## Kernel statements

[PythonLongCompare.lean](LNF/PythonLongCompare.lean) supplies the actual
signed-size/first-different-digit arithmetic. A finite base-2^30 Horner value
is bounded by its digit length and bounded below by its normalized highest
digit. It has unique normalized length and unique bounded digit contents at
that length. Signed integer-value equality therefore derives equal signed
sizes and equal digits; the descending scan returns zero exactly for this
integer equality. These conclusions are proved from ordinary normalization
and digit bounds, rather than comparator or equality-output certificates.

Digit subtraction stays within signed32. The allocation-derived maximum
digit count ensures sizes, size difference, initial loop index, every possible
nonnegative decremented loop index and the terminal -1 fit signed64. The
sign-adjusted result is also signed64. No wraparound substitutes for C signed
overflow checks. Only equality semantics is claimed for set EQ queries;
numeric ordering for every rich-comparison operator is a separate obligation.

[NativeLongCompare.lean](LNF/NativeLongCompare.lean) takes initialized owned
eight-byte size reads and four-byte digit reads, ordinary normalization and
allocation-length room. Signed size decoding is derived from the byte load.
It constructs its own finite descending scan, selected branch, result and
ordered events. Every digit pair has owned initialized loads. The final heap
and allocation list are derived to be the initial ones from the actual
read-only steps; no callback frame/no-op hypothesis is supplied.

The exact source-expression counts are:

| Actual branch | Memory expressions |
| --- | --- |
| Unequal signed sizes | 2 size reads |
| Equal signed sizes | 4 size reads + 2 per inspected pair |
| Equal integer values | 4 size reads + 2 per magnitude digit |

Every repeated size expression is retained, including the absolute-count
initialization and final sign selection. The number of inspected pairs is
bounded by the magnitude digit count. Equal values force the entire scan;
the proof does not infer constant comparison cost from vertex count.
The owned byte trace also has a matching library/lifetime payload with all
live allocations preserved.

## SAME temporary acquisition and operand body

[SourceNativeSetLongCompareBody.lean](LNF/Reducible/SourceNativeSetLongCompareBody.lean)
constructs the SAME existing saved-table/startkey INCREF run on the aligned
projection of the initial byte heap. It derives the exact held byte heap from
that counter store. Initial key size/digits survive by their actual offsets;
query size/digits survive by ordinary initial counter-range separation.
Both field frames are proved internally. The integer body then runs on this
constructed held heap and preserves its acquired count+1. Prefix and body
compose into one byte/lifetime execution, bounded by seven plus twice key
magnitude digit count memory expressions. Valid bytes are preserved.

No completed body, desired comparator result, return heap/count, output trace,
field frame or post-callback certificate is an existence premise. The inputs
are initial physical fields, live ownership, normalization, signed room and
range separation. This closes the integer BODY handoff after acquisition.

Type/slot dispatch and Py_RETURN_RICHCOMPARE Boolean singleton INCREF,
RichCompareBool consumption and result DECREF are not yet executed. The body
returns a signed difference, which must not be mistaken for RichCompareBool's
zero/one/error code. This batch stops with the temporary reference held; the
complete comparison's return code/heap/count remains uncoupled from the
previous temporary DECREF/current-control theorem.

## Preservation, remaining work and audit

Only the four cost rows gain appended roots/remaining text. Other 183 rows,
top metadata, every status and all preceding runtime booleans are preserved.
Five precisely scoped flags are added. Both papers remain incomplete and the
Goal stays active. All original proof/resource/checker guards remain in force.
The focused guarded build passed for all 473 dependencies of the acquisition
composition, including all three new modules.

Workspace full unchanged guarded audit passed at 2026-10-07T10:26:58.966409+00:00 with 544 Lean sources and 5046 declaration roots. All 37 new public roots use only accepted logical axioms; all 5009 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact three new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.

Periodic snapshot a15ca556892d captured new sources before registration and
correctly failed for unaudited local declarations. Its failed evidence remains
preserved. The current complete registration resolves that specific guard;
the full unchanged audit and immutable checkpoint are required below.

Next: exact-integer rich type/slot dispatch, Boolean-return/consumption/refcount
body on these SAME loaded operands and held heap, then temporary DECREF and
current restart controls. Unicode fast comparison, zero deallocator, query
comparison-error cleanup, restart termination, whole current probe and
augmented finite/GC-created rows remain. Hash/equality/type/dictionary/caller/
global alias/count/GC-list/signed room, thread/collector/error/debug/ABI/library/
allocator/compiler/source-binary/machine/full runtime/amortization and all
prior seed/header/later-stage/backend/cost/correctness/correction/empirical
gates remain. There are still 55 unfinished reducible and 110 irreducible rows.


Independent immutable checkpoint 20261007T102825Z-939a7b099eca, commit 939a7b099ecadf93f12313248cc0e871087fee1b, passed at 2026-10-07T10:28:32.356398+00:00 with 544 sources/5046 roots, atomic capture and every full original checker constraint. All 37 new roots are independently confirmed. The prior periodic failure for declarations captured before registration remains preserved; the current registered proof state passes unchanged guards. Both paper flags remain false. Trusted Stop captures final turn documentation.


## Normal integer rich EQ continuation

Four modules/42 roots in [NATIVE_LONG_RICH_COMPARE_REVIEW.md](NATIVE_LONG_RICH_COMPARE_REVIEW.md)
compose actual same-type rich code-symbol/long checks, integer body, Boolean
INCREF/consume/DECREF and normal depth/limit entry/leave field effects. Ordinary
initial fields/geometry derive 0/1 equality code and heap/count restoration;
SAME set temporary acquisition/DECREF and original controls compose from the
initial packet. TLS/current-thread/interpreter-pointer acquisition and field/
symbol/ABI/source-binary binding remain unexecuted/unproved. Field payload
bounds exclude those costs; general/Unicode/error/runtime/full-paper gates
remain. Prior proofs, guards, flags and statuses preserved; both incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T10:52:10.039250+00:00 with 548 Lean sources and 5088 declaration roots. All 42 new public roots use only accepted logical axioms; all 5046 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
