# Native client footprints and shared receiver frames

## Verified starting point

Trusted Stop checkpoint `20261007T012754Z-8ecb3cdbe82b`, commit
`8ecb3cdbe82bc037d25670a87930d0f34a71c3da`, passed 420 sources and 4209 roots.
Lean is 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
The preceding 38 receiver readiness/history roots are preserved. This batch adds
eight modules and 40 roots. Neither paper is complete.

## Exact writes and derived region footprints

`NativeWordFootprint` identifies actual store addresses, memset buffer members
and memcpy DESTINATION members. Reads write nothing. For actual owned steps,
the write belongs to its valid target range. Every owned memory run derives its
write footprint; subviews transport that footprint to enclosing regions. An
arbitrary client buffer disjoint from those regions retains every word. This
frame is proved from executed writes, not assumed as a completed output.

`SourceNativeSetFootprint` expands the actual source event lists. Key-only clean
reads and old key/cache reads introduce no writes. Each returned clean insertion
writes the actual indexed key/hash pair. Every old-slot native rebuild constructs
SAME owned events with writes inside the computed destination table. Literal
staging writes stay in that table and the receiver header, retaining conditional
fill assignment and initialized fill/used reads. `SourceNativeSetBodyFrame`
constructs the same successful body/output/cost with these derived events and
footprint; the detailed rehash relation fixes its actual final heap.

## Allocation, scratch copy and retirement

`SourceNativeSetLifetimeFrame` derives arbitrary protected client leases and words
through that same body and the actual original-pointer exit. Actual guarded malloc
frames all old live payload views; its fresh table is disjoint from those views.
Old-table retirement preserves a protected nonempty view or whole owner from
initial range separation. The new current stored result/cost is unchanged by
adding the frame proof. No desired final frame/owner/result is an input.

`SourceNativeSetSmallBodyFrame` retains actual scratch copy BEFORE alias clearing.
Its combined event footprint lies in the object and scratch ranges. Scratch is
not substituted for the ORIGINAL table pointer in the release decision. Protected
clients are framed through the same copied-source rebuild.

`SourceNativeSetResizeFrame` constructs all five choices with the same native and
decoded result/cost, actual destination identity and protected borrowed-view/
whole-owner/word facts. Computed small storage, actual successful returned pointer
and unchanged error storage determine the destination. Normal continuation
readiness follows from the same field/result and actual allocation/exit phases.
No-op/error and successful paths remain distinct; malloc error retains clients.

## All stored calls and one result for every other receiver

`SourceNativeSetCallFrame` composes the SAME lookup and literal counter/key/cache
prefix with the selected resize result. All six stored-call branches derive
protected words and leases, exact result/cost and current receiver readiness.
Unused-add allocation failure retains its actual write. Whole original owners
other than the retired table also retain membership, supplying the stronger
provenance needed for a later external-table release.

`SourceNativeSetOtherReceiverFrame` transports those derived word facts to another
receiver's initialized mask/table/fill/used fields and actual entry array on the
SHARED heap. Its borrowed object/table views and WHOLE external current table owner
survive. Its unchanged counts/allocation/metadata and shared scratch ownership
derive continuation readiness. Inputs are ordinary initial stored fields/live
ranges and separation from the current receiver's object/table/scratch regions.

The universal theorem constructs ONE current call/result/cost, then preserves
ALL mapped separated other receivers on that same final heap. It does not choose
a different result for each observer. The representation transport lemma accepts
derived word frames; ordinary-input existence obtains those frames internally
from actual source memory effects. A wanted final frame/output/history/cost is
never an ordinary-input existence premise.

## Scope and next proof

These are conditional aligned eight-byte word CLIENT header/table/scratch and
payload lifetime effects, with stable values, explicit layout and primitive
fresh-return/retirement interfaces. None represents logical initialization or
lease validity, not physical allocator zeroing. Key refcount/callback/GC/exception
state, allocator metadata/library/byte/compiler/ABI/source-binary/integer/machine
effects are outside this client footprint theorem. Full physical flags stay false.
No host/vendor/empirical evidence is added.

Generic exported phase paths alone do not certify arbitrary body writes. Actual
footprints here are derived from detailed native rebuilds and literal prefix
functions through the same constructed result. Other receiver separation excludes
overlapping mutated ranges; alias pointer cells in protected ranges retain words,
while aliases of the current object observe its updated stored fields.

NEXT: expose selected destination geometry in the SAME per-call shared registry
update and derive post-update separation/readiness; compose actual graph succ/pred
calls, self-loop/error prefixes and constructor iterator histories. Actual graph
identity/address/dictionary binding, object/dictionary/iterator births/errors,
refcount/callback/GC and graph copy/merge/clear/rollback/full runtime remain open.
All prior later-stage/backend/correctness/full corrected arithmetic/empirical
obligations remain. Reducible first; both papers and the Goal stay unfinished.

## Audit

Focused guarded verification passed through `SourceNativeSetOtherReceiverFrame`.
Full unchanged guarded audit passed at 2026-10-07T01:59:29.410600+00:00 with 428 sources and 4249 declaration roots. All 40 new roots use accepted logical axioms only; all 4209 preceding roots retain their audited axiom sets. Current Lean/claims/paper hashes and pinned compiler commit match. Prior Lean sources are unchanged except appended imports/audit roots, with original byte prefixes intact. Only four cost rows gain roots/remaining text; all other 183 rows/top metadata and every row status are unchanged. All 24 enumerated protected inputs and all other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree and all original checker/resource guards pass. Existing runtime flags and both paper flags are unchanged and incomplete; only new scoped client-frame flags are added. Trusted Stop performs the immutable checkpoint audit after this turn.


Native shared-registry and graph-call batch: seven modules register 48 roots. Actual selected destination geometry derives post-update object/table/scratch separation, all peer stored fields and whole-owner readiness on ONE shared heap. Finite registry histories use actual current records and stop at the first allocation error. Native graph receiver addresses are bound to the existing succ/pred dictionary references and object history records. Ordered finite graph calls internally construct each source request from its CURRENT native receiver and update that SAME native result and source record together. Actual emitted events project to SourceGraphSetRun; allocation failure or remove-missing KeyError stops before another request while retaining the actual partial write. The literal succ[a] then pred[b] request list has normal/error execution, including a=b self-loops without a distinct-endpoint premise. Normal runs derive continuing global native/source readiness; every returned result retains binding and separation, and executed-event/cost counts agree and are bounded by requested calls. Ordinary initial representation, live shared ranges, stable values and fresh primitive payload provenance are inputs; desired output, history, frame or cost bounds are not existence premises. Scope remains conditional aligned eight-byte word CLIENT effects and dictionary/set API binding. Native dictionary/object/iterator construction, errors, refcount/GC/callback/exception/allocator metadata/library/byte/compiler/ABI/source-binary/type/integer/machine, constructor iterator interleaving, copy/merge/clear/rollback and whole runtime remain open. NEXT: compose owned empty receiver births with shared registry insertion and actual graph constructor/iterator histories, retaining allocation/error prefixes and actual source order. All prior later-stage/backend/correctness/full corrected arithmetic/empirical obligations remain unfinished. Four cost-row statuses and both paper flags are unchanged; the Goal stays active. See [NATIVE_SET_REGISTRY_REVIEW.md](NATIVE_SET_REGISTRY_REVIEW.md).
