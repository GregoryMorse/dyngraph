# Native receiver readiness and history review

## Verified starting point

Trusted Stop checkpoint `20261007T011512Z-35b357587fde`, commit
`35b357587fde35d09934a5f944edbf2c32ffc16c`, passed 416 sources and 4171 roots.
Lean is 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
The preceding 20 resize/stored-call client roots are preserved. Both paper flags
remain false. Four modules add 38 public roots in this batch.

## Actual current owners and scratch lifetime

`SourceNativeSetResizeReady` defines initial readiness by current external WHOLE
table owner membership and object separation, live scratch ownership, and scratch
separation from object/current table. These are ordinary initial live-range facts.
They are necessary: a scratch view inside an old allocation cannot remain live
after that owner is freed. A desired final lease/frame is never an input.

Generic exit lemmas derive surviving borrowed views and whole owners from range
separation. Actual successful malloc steps introduce the returned WHOLE table
owner. Old-pointer release preserves that new owner and disjoint scratch views.
Small current tables follow from computed capacity, final embedded flag, stored
pointer and existing body output; they need no separate external allocation owner.
Malloc error retains the original client allocation state and readiness.

The enriched ordinary-input resize theorem constructs readiness with the SAME
native body/result/exit and decoded resize/cost. Its successful large branch uses
the actual returned pointer directly, rather than attempting to infer whole owner
membership from an arbitrary borrowed subview or coarse phase path. Prior proofs
are preserved. `SourceNativeSetCallReady` carries the same property through every
stored call branch and actual post-write guard/minimum/resize. Prefix-only calls
retain current ranges; array length is derived unchanged under their actual write.

## Finite receiver execution

`SourceNativeSetReceiverHistory` keeps current client allocations, native heap,
actual table pointer and stored state in each receiver state. Requests supply
ordinary stable valid entry values and state-dependent primitive allocator
responses. Their allocator contract guarantees only a valid fresh payload range
IF an actual guarded return succeeds under current valid live allocations. It
does not assume success, a complete call, output/history or any wanted budget.

Every chronological call carries the SAME native loaded-table lookup and cost,
owned write prefix, selected client resize path, decoded stored call, final fields/
counts/current storage and readiness. A successful call supplies the actual state
for the next request. Metadata validity for continuation follows from its same
decoded call, allowing another ordinary-input lookup. The first allocation error
stops before another request and retains its actual incremented fill/used and
entry write. The failed call contributes one cost record and no successful branch.

Finite execution is constructed from the initial receiver readiness and ordinary
request contracts. Normal-prefix readiness and exact computed metadata walk are
derived by induction through the SAME calls. Normal key/cache/no-hole invariants
follow from ordinary initial logical invariants and stable valid entry values.
Every returned outcome retains valid client heap/ranges, initialized stored words,
count agreement, current storage and scratch readiness. The error's physical
counter values are derived; its unchanged capacity equals the preceding normal
prefix capacity. Cost-record count is successful branches plus one on error and
is at most requested calls. No completed per-receiver history is supplied.

## Actual empty reset and computed retained capacity

`SourceNativeSetReceiverBirth` begins with the actual owned eight-slot minimum
reset, not an assumed decoded empty output. Ordinary valid live object/scratch
ranges derive owned reset execution, initialized stored birth, current small
storage and initial readiness. This reset alone does not establish object/type/
refcount/GC allocation or full constructor semantics.

The same finite native receiver run then derives normal-prefix metadata equal
to `pythonSetMetadataHistory` of its actual successful branch list. Count agreement
and the metadata capacity theorem give retained capacity at most
`8 + 8 * computedHistoricalPeakUsed`, including a final failed add. Birth execution,
history, fields/ranges/counts, normal logical invariants, historical capacity and
call-count bounds are all constructed from ordinary inputs. No desired history,
accepted result, output, capacity bound or final owner/frame is a premise.

## Scope and next proof

These are conditional aligned eight-byte word CLIENT proofs with stable values,
explicit layout and primitive fresh-return/retirement interfaces. None denotes
logical initialization/lifetime validity, not physical allocator zeroing. Exported
phase paths remain projections: arbitrary membership alone does not certify a
literal native body or arbitrary byte implementation. The result/history proofs
construct their paths and same decoded/native outputs through existing detailed
body helpers. No host/vendor or empirical evidence is added.

NEXT: expose exact native write footprints and derive other-receiver/alias/iterator
frames from shared valid live ranges, then bind the SAME native receiver histories
to actual graph succ/pred calls. Full graph object/dictionary/iterator births and
exceptions, constructor errors/copy/merge/clear/rollback, installed allocator/
refcount/GC/callback/type/value/byte/compiler/source-binary/integer/machine/runtime
remain open, along with all prior later-stage/backend/correctness/full corrected
arithmetic/empirical obligations. Full physical implementation flags stay false.
Reducible first; neither paper nor the persistent Goal is complete.

## Audit

Focused guarded verification passed through `SourceNativeSetReceiverBirth`.
Full unchanged guarded audit passed at 2026-10-07T01:26:49.437311+00:00 with 420 sources and 4209 declaration roots. All 38 new roots use accepted logical axioms only; all 4171 preceding roots retain their audited axiom sets. Current Lean/claims/paper hashes and pinned compiler commit match. Prior Lean sources are unchanged except appended imports/audit roots with original byte prefixes intact. Only four cost rows gain roots/remaining text; all other 183 rows/top metadata and all row statuses remain unchanged. All 24 enumerated protected inputs and all other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree and all original checker/resource guards pass. Only the scoped client receiver readiness/history flag advances; full physical implementation flags and both paper flags remain false. Trusted Stop performs the immutable checkpoint audit after this turn.


Native client footprint/frame batch: eight modules register 40 roots. Actual owned word events derive exact write addresses and staging/rebuild footprints. SAME body/scratch/malloc/original-pointer release derives protected live words/views/whole-owner frames through all five resize and six stored call choices. ONE same-result call preserves ALL mapped separated other receivers' actual fields/counts/current storage/whole owners/readiness on the shared heap, from ordinary initial ranges. No completed output/history/cost/final-frame certificate is an existence premise. Scope excludes key refcount/callback/GC/exception and allocator metadata/library/byte/binary/machine effects; actual graph address/receiver binding, shared post-update separation and whole runtime remain open. See [NATIVE_SET_CLIENT_FRAME_REVIEW.md](NATIVE_SET_CLIENT_FRAME_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.
