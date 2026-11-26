# Normal integer EQ and set reference/control composition

Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. Four new modules/42 public roots.
Initial independently verified immutable Stop checkpoint:
20261007T102938Z-848a9574b9be, commit
848a9574b9be2d7b8a04fc670b9fd0526ec7b758 (544 sources/5046 roots).
Previous turn: verified progress, all 37 integer-body roots passed immutable Stop.

## Primary source

For equal operand types, dispatch skips reflected subtype comparison and loads
the left rich slot. The integer wrapper checks long-subclass flags before its
comparison body. EQ converts the signed difference to a Boolean singleton
with INCREF. RichCompareBool recognizes the Boolean type, tests singleton
identity and releases the result. See [object dispatch and Boolean consumption](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/object.c#L616),
[EQ return macro](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/object.h#L497),
[Boolean interface](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/boolobject.h#L9)
and [integer type check](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/longobject.h#L12).

Without USE_STACKCHECK, normal recursion entry increments depth and compares
it with the interpreter limit. Room below that limit skips the recursive-error
checker. Leave decrements depth. See [recursion guard](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_ceval.h#L54).
The previous review supplies pinned long_compare arithmetic/body provenance.

## Conditional field profile

This batch executes the normal path for distinct non-null operands sharing
the supplied exact-integer type symbol. The loaded non-null rich slot must
equal the supplied symbol of pinned long_richcompare; the long-subclass bit
must be present. Singleton headers, positive counts and signed increment room
are ordinary initial memory observations. The two singleton pointers differ,
are non-null and differ from NotImplemented. Size/digit representations are
the previous ordinary normalized inputs.

Recursion depth and limit addresses are borrowed physical field inputs.
The current-thread/TLS getter, tstate->interp pointer load and acquisition of
the ceval limit-field address are **not executed by this field model**.
Address-to-field, static symbol-to-pointer/code, installed slot/type/ABI,
vendor-patch and source-to-binary/compiler binding remain unproved. No claim
of complete PyObject_RichCompare machine execution or total cost follows.
Ordinary non-debug headers, 64-bit count/pointer fields, 32-bit recursion ints,
30-bit digits, little-endian encoding, no external mutation during the packet
and no USE_STACKCHECK are conditional inputs/profile boundaries.

## Kernel work

[NativeByteCountEffects.lean](LNF/NativeByteCountEffects.lean) proves literal
owned read/store increments and decrements with their actual four/eight-byte
widths and signed room. The eight-byte effect projects to the existing
ordinary reference-count source run when its word ownership/alignment holds.
Stores overwrite their actual ranges, disjoint stores commute, and storing
the observed initialized count restores its bytes. These are proved encoding
facts, not return-state/frame hypotheses. The primitive exposes arithmetic;
it never executes a zero-reference deallocator.

[NativeLongRichPrelude.lean](LNF/NativeLongRichPrelude.lean) constructs normal
depth increment and limit read from initial owned fields and depth/limit range
separation. The depth+1 comparison is derived from initial recursion room.
It also constructs same-type dispatch and both long-subclass checks, retaining
repeated type/flag reads and the actual loaded rich code symbol. Operand and
dispatch field frames through actual counter stores are proved internally.

[NativeLongRichCompareBool.lean](LNF/NativeLongRichCompareBool.lean) then builds:

1. Normal recursion-field entry.
2. Same-type rich-slot dispatch and integer operand checks.
3. SAME previous literal long_compare body.
4. EQ singleton selection and actual count INCREF.
5. Actual recursion-depth decrement.
6. Boolean type read and singleton-identity conversion.
7. Actual result DECREF.

The result is zero/one, with one exactly when represented integer values are
equal. The signed long_compare difference is never used as a Boolean/error
code. Singleton count starts positive, so its incremented count exceeds one;
consumption returns a positive count and calls no deallocator. The interleaved
depth and singleton writes restore the **whole input byte heap**, including
their counts. This is derived from the actual writes, byte encoding and
initial range geometry; no callback no-op, desired return heap/count/code or
output/frame/trace certificate is supplied.

[SourceNativeSetLongRichCompare.lean](LNF/Reducible/SourceNativeSetLongRichCompare.lean)
starts with the original initial set fields and query/key representations.
The existing SAME saved-table/startkey INCREF constructs its held byte heap.
All needed callback fields survive by initial geometry and internally proved
store frames. The normal rich EQ packet executes on that heap and derives
its restoration. Temporary DECREF then restores the original key count and
initial heap; its pre-decrement count exceeds one, so no last-reference
handoff occurs. Original owned table/key/mask observations therefore justify
the subsequent source controls. Both lookup and add select found for equality,
next otherwise; this normal integer packet cannot force a restart or error.
All phases have a composed byte/library/lifetime realization.

## Payload counts and limits

| Modeled phase | Scalar field read/store count |
| --- | --- |
| Normal recursion depth/limit fields | 3 |
| Same-type dispatch and long checks | 8 |
| Existing integer body | at most 4 + 2 per magnitude digit |
| Boolean INCREF | 2 |
| Recursion leave field | 2 |
| Boolean type check and DECREF | 3 |
| Rich packet | at most 22 + 2 per magnitude digit |
| Set acquisition + rich packet + temporary DECREF/controls | at most 30 + 2 per magnitude digit |

These bounds count only modeled field payloads. They exclude current-thread,
TLS and interpreter-pointer acquisition and all unresolved caller/library/
machine costs. They do not assert constant equality cost in vertex count.

## Preservation and remaining work

Five precisely scoped runtime flags added; all preceding booleans remain.
Only four cost rows gain appended roots/remaining text. Other 183 rows,
top metadata and every status are preserved. Both papers remain incomplete;
the Goal stays active. The focused guarded build passed all 477 dependencies,
including all four new modules, with no pending Lean diagnostics.

Workspace full unchanged guarded audit passed at 2026-10-07T10:52:10.039250+00:00 with 548 Lean sources and 5088 declaration roots. All 42 new public roots use only accepted logical axioms; all 5046 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.

Periodic immutable snapshot 5c9235cdd320 captured the in-progress source packet
before its reserved-word binder was repaired, and correctly failed compilation.
The failed evidence remains preserved. Current focused builds pass; the full
unchanged checker and new immutable checkpoint below are required separately.

Next: current-thread/TLS and tstate/interpreter/ceval pointer/header acquisition,
exact field/code/global-symbol binding, then integrate this normal comparison
packet into the actual entry/type prefix and current probe. Derive restart
termination and augmented finite/GC-created rows. Unicode fast comparison,
recursion overflow/error, USE_STACKCHECK, general subclass/reflected/
NotImplemented/IsTrue/deallocator callbacks and query-error cleanup remain.
Full graph-key type/hash/dictionary/caller/global/count/GC/thread/runtime
binding and every prior seed/header/later-stage/backend/cost/correctness/
correction/empirical gate remain. There are still 55 unfinished reducible and
110 irreducible rows.


Independent immutable checkpoint 20261007T105318Z-f735d9f879f3, commit f735d9f879f3b06c93a429c55449cda55843e542, passed at 2026-10-07T10:53:25.339528+00:00 with 548 sources/5088 roots, atomic capture and every full original checker constraint. All 42 new roots are independently confirmed. The prior in-progress compilation failure remains preserved; the current repaired, registered state passes all unchanged guards. Both paper flags remain false. Trusted Stop captures final turn documentation.


## Current-thread pointer walk and entry composition

Five modules/35 roots in [NATIVE_THREAD_ENTRY_RICH_REVIEW.md](NATIVE_THREAD_ENTRY_RICH_REVIEW.md)
retain the pinned relaxed global current-tstate load (this getter is not TLS),
read SAME selected thread's interpreter after depth increment and derive the
loaded interpreter's limit address. Thread-aware normal integer EQ, SAME set
acquisition/temporary return and actual matching hash/key/type prefix now
compose from ordinary initial owned fields/geometry, deriving original heap/
key count and equality code. Atomic tag remains; no callback no-op or desired
return/frame/trace certificate is supplied. Layout/global/atomic/GIL/ABI/
installed binding, non-normal paths, mathematical key/hash/probe/whole runtime
and all full-paper gates remain open. All previous proofs/flags/statuses stay.

Workspace full unchanged guarded audit passed at 2026-10-07T11:15:12.260093+00:00 with 553 Lean sources and 5123 declaration roots. All 35 new public roots use only accepted logical axioms; all 5088 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.
