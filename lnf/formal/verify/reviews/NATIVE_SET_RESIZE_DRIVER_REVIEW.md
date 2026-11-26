# Native resize and stored call client driver review

## Verified starting point

Trusted Stop checkpoint `20261007T005901Z-a84ea6d2a09d`, commit
`a84ea6d2a09d4293c74e7690888ada901a861a25`, passed 413 sources and 4151 roots
under Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
The preceding 48 allocation/lifetime roots are preserved. Both paper flags were
false and remain false. This batch adds three modules and 20 roots.

## Literal resize choice and constructed result

`SourceNativeSetResizeChoice` reads initialized native fill, used, mask and table
fields. Computed capacity eight selects embedded no-op, embedded dummy-purge
scratch copy, or external-table shrink from the ORIGINAL table pointer and actual
fill/used equality. Other capacities use the actual guarded PyMem_NEW response to
select memory error or the returned pointer. A selected normal choice derives
small capacity or an actual allocator return; success is not assumed.

`SourceNativeSetResizeDriver` constructs all five paths from ordinary live range,
initialized stored field, count/allocation, signed minimum, stable value and raw
allocator provenance inputs. The same existing native body/scratch-copy helpers
and original-pointer exit produce final client allocations/heap, stored array and
metadata, live current storage, key permutation and scan/probe bounds together.
Normal states normalize to the computed resize stored state. No-op retains the
current words/allocations with owned observations and zero rehash work. Memory
error keeps all current client fields/allocations and also has zero rehash work.
No expected completed result, history, acceptance or wanted budget is an input.

The exported `NativeSetResizeClientPath` records phase chronology. It is a
projection of the constructed execution: its generic owned-memory phase alone
does not characterize every literal body instruction. Arbitrary membership in
that projected relation is not asserted to imply the native result theorem.
Ordinary-input existence constructs the path and result through the same detailed
native body helpers, with the same decoded resize/cost witness and final matching.

## All stored call branches from the same native prefix

`SourceNativeSetStoredCall` constructs the actual frozen-key lookup, preserving
answer, positions, rounds and equality-call counts. Its owned prefix performs
the same entry/counter writes. Existing-add and missing-discard return unchanged;
found-discard writes the dummy and decrements used; unused-add either stays or
continues into the selected resize. The growth guard and minimum read the actual
POST-WRITE fields. Minimum signedness, prefix count agreement, array allocation
and current storage follow from ordinary preceding invariants.

The native resize result normalizes to the same `SourceSetStoredCallRun` result
and exact lookup/rehash cost. On allocation failure, that source call has an error
outcome and the client result retains the written key and incremented fill/used;
the old mask/table remain. Failure is not rolled back or replaced by success.
All outcomes derive valid live client ranges/heap, actual stored field decoding,
current storage, counts and allocation layout. Every executed lookup index has
initialized owned pointer/cache reads. Rehash scans are at most old capacity;
rounds and slots are bounded by updated used and computed capacity. Normal calls
preserve the preceding logical placement/key/cache invariant when that ordinary
input invariant is supplied.

`NativeSetStoredCallClientPath` similarly exports prefix/resize chronology. The
existence theorem constructs that trace, native lookup, same decoded call and
native result together. It does not make arbitrary projected-path membership a
standalone whole implementation certificate.

## Physical boundary and next proof

These are conditional aligned eight-byte word CLIENT proofs. Inputs include
stable value interpretation/valid signed cache, explicit layout and primitive
fresh valid malloc payload provenance. None in fresh/retired client projections
denotes initialization/lifetime validity, not physical malloc/free zeroing.
Installed allocator bookkeeping/library, byte/compiler/ABI/source-binary,
refcount/callback/GC/exception objects, concrete integer/type/hash/equality and
machine runtime remain open. No host or vendor evidence is added in this batch.
Full physical implementation flags remain false; only scoped client flags are added.

NEXT: derive current whole-table owner membership, object separation and retained
scratch readiness through every normal native call, then construct SAME receiver
histories from native birth and attach actual graph receivers. Stack/scratch views
must be framed across retirement, rather than assumed live after a freed old
table. Complete graph construction/copy/merge/clear/rollback, actual runtime and
all prior later-stage/backend/correctness/full corrected arithmetic/empirical
obligations remain. Reducible first; neither paper nor the Goal is complete.

## Audit

Focused guarded verification passed through `SourceNativeSetStoredCall`. All 20
public roots are registered; imports/audit roots append to prior byte prefixes.
Only four cost rows gain roots and remaining text; all row statuses are unchanged.
Full unchanged guarded audit passed at 2026-10-07T01:13:06.548401+00:00 with 416 sources and 4171 declaration roots. All 20 new roots use only accepted logical axioms; all 4151 preceding roots retain their audited axiom sets. Current Lean/claims/paper hashes and pinned compiler commit match. Prior Lean sources are preserved except appended imports/audit roots with original byte prefixes intact. Only four cost rows gain roots/remaining text; all other 183 rows/top metadata and every row status are unchanged. All 24 enumerated protected inputs and all other tracked paths outside the allowed proof/bookkeeping set remain unchanged. Inventory/ledgers agree, original checker/resource guards pass, existing full physical flags and both paper flags remain false. Trusted Stop performs the immutable checkpoint audit after this turn.


Native receiver readiness/history batch: four modules register 38 roots. Ordinary initial range separation derives actual whole-table owner survival and retained scratch leases through SAME resize/release and all stored call outcomes. Finite native single-receiver execution uses actual current heap/fields and state-dependent primitive allocator responses, stops at the first allocation error, and retains its partial add. Normal prefix readiness/metadata/placement invariants and all-outcome returned native fields/counts/live storage/call counts are derived. Owned empty reset supplies birth; SAME history gives retained capacity <=8+8*computedHistoricalPeakUsed even on failure. No completed history/output/cost/final-owner/frame is an existence premise. Shared graph/other-receiver/alias/iterator frames and allocator/refcount/GC/byte/binary/machine/full runtime remain open. See [NATIVE_SET_RECEIVER_HISTORY_REVIEW.md](NATIVE_SET_RECEIVER_HISTORY_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.
