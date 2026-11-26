# Native client allocation and resize lifetime review

## Previous verified state and physical boundary

Trusted Stop `20261007T003345Z-5e16f9847d1f`, commit
`5e16f9847d1f7424cc821f257288ced8b16095ef`, passed 407 sources/4103 roots and all
original guards. The preceding 46 clean/rebuild/resize-body roots are preserved.
This job continues the SAME native fields, caches, index/control traces and final
body result, adding client allocation lifetimes and the actual exit choice.

Ordinary inputs are current live allocation ranges, valid/fresh primitive returned
blocks, existing initialized set/table fields/counts and actual old allocation-owner
membership. No desired completed call/output/history/cost, accepted repair or
wanted frame is supplied. Allocator provenance states only that an actual guarded
malloc return has a valid fresh payload range. It is an explicit primitive boundary,
not a proof of installed PyMem/malloc/free, allocator metadata, byte/compiler/GC/
refcount/callback/dynamic-value or machine implementation. Existing full flags stay
false. No new host/vendor evidence is claimed.

## Client lifetime and fresh allocation

`NativeWordLifetime` registers the named buffer equality instance and derives
retirement membership, validity, disjoint live owner relations and retained borrowed
views. An actual retired owner is removed from the current live range list. Its
nonempty views lose ownership and cannot justify a later owned read; other live
ranges and their client words are framed. Current addresses may later be reused.

The retired client-word view maps its former words to None. This is logical lifetime
invalidation, NOT a claim physical free zeros/erases bytes. Real allocator bookkeeping
is not modeled as a completed implementation. `NativeWordAllocation` similarly
marks a fresh payload uninitialized until source stores/clears it. Valid/fresh
return ranges derive existing client frames, new ownership and range/heap validity.
These effects do not overwrite protected client buffers or fabricate initialization.

## Guarded malloc and original-pointer exit

`SourceNativeSetMalloc` retains the literal PyMem_NEW guard with sixteen-byte entries.
Rejected byte products and actual allocator failure yield an unchanged current
client heap/allocation state. Actual success creates the typed fresh payload and
new target ownership; current set fields, tables and existing leases are derived
frames. Source allocation success/failure is not assumed or replaced by a wanted
complete resize. Both outcomes exist from the raw response and ordinary returned-
range provenance. Interpreter exception state and allocator implementation remain
open.

`SourceNativeSetResizeExit` bases its choice on the ORIGINAL captured pointer.
The new table or copied scratch pointer never replaces it in the free decision.
Embedded old storage is retained; a heap old table requires actual whole-owner
membership and is retired only after the rebuild. Retained object/new table word
frames and live ownership follow from range disjointness, not supplied final frame
certificates. Old nonempty table leases become invalid. Exact captured old-malloc
flag follows from the initial actual stored table pointer.

## No-op/error and completed body compositions

`SourceNativeSetResizeNoop` derives initialized mask/table/fill/used observations
and the computed embedded/no-dummy immediate return. It inserts no table clear,
allocation, rebuild or retirement. The SAME decoded resize has zero rehash work;
this is not a zero whole-machine-cost claim. Overflow or malloc failure preserves
current client fields, and an unused-add allocation error preserves the real
already-written key/counters instead of rolling them back or assuming success.

`SourceNativeSetResizeLifetime` composes the SAME successful computed body with its
original-pointer exit. New current fields, arrays/counts/keys, live storage, heap
ranges and scan/probe totals survive; a freed old table is not left live. Actual
malloc success also composes with the same body and release, deriving the current
receiver result from ordinary inputs. This is a conditional client-memory/lifetime
composition, not a completed allocator/library or full caller/refcount/GC proof.

## Audit and next job

Six modules register 48 roots. Focused guarded verification passed through
`SourceNativeSetResizeLifetime`. Full unchanged guarded audit passed at 2026-10-07T00:56:12.870404+00:00 with 413 sources and 4151 declaration roots. Current Lean/claim/paper hashes and pinned compiler commit match. All 48 new roots use accepted logical axioms only; all preceding roots retain their audited axiom sets. Prior Lean sources are unchanged except appended imports/audit roots, with original byte prefixes intact. Only four cost rows gain exact roots/remaining text; the other 183 rows/top metadata and protected manuscripts/prototype/checker/toolchain/tools/witness inputs are preserved. Inventory/ledgers agree and both paper flags remain false. Trusted Stop performs the immutable checkpoint audit after this turn. Four existing cost
rows gain scoped roots/remaining text; other rows and every protected source/input/
checker/toolchain/tool/witness are preserved. Both papers and the Goal stay open.

NEXT: one ordinary-input client driver covering computed-size no-op, small alias/
shrink, large malloc failure/success and captured original-pointer release. Then
complete SAME stored add/resize calls and receiver histories; actual allocator/
refcount/value/callback/GC and graph construction/copy/merge/clear/rollback, concrete
integer/container/interpreter/machine and later-stage/backend/correctness/full
corrected arithmetic/empirical obligations. Preserve all original resource and
checker guards, baseline/corrections and witnesses.


Native resize/stored-call driver batch: three modules register 20 roots. Literal initialized fields and actual guarded malloc response select all five resize paths. Ordinary inputs construct SAME native body/original-pointer release and final client fields/counts/keys/current storage/costs. ALL six stored call branches compose SAME lookup and owned prefix with actual post-write guard/minimum; malloc error retains the partial add. Exact decoded call/result and lookup/rehash cost identity, every executed owned initialized lookup read, normal logical invariants and error field values are derived. Scope is conditional aligned-word client composition; projected phase paths alone do not certify arbitrary native body executions. Native current-owner/scratch readiness and histories, allocator/refcount/callback/GC/byte/source-binary/machine/whole graph and paper obligations remain open. See [NATIVE_SET_RESIZE_DRIVER_REVIEW.md](NATIVE_SET_RESIZE_DRIVER_REVIEW.md). Four cost-row statuses and both paper flags remain unchanged; the Goal stays active.
