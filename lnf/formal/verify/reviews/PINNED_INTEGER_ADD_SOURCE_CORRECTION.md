# Pinned add source correction and acquired-query packet

Lean4.35.0-rc3, compiler commit470d5ce1400764999581fd26d5d72b00d990b0f4.
Initial verified immutable Stop checkpoint20261007T123109Z-54eaa54384dd,
commit54eaa54384dd675bf1fcf4dabb35c4eb09cb5eac:561 sources/5218 roots.
Previous turn made kernel-verified progress; its source attribution requires
the correction below. Six modules/50 new roots repair the binding and construct
the actual pinned normal query acquisition/probe/terminal packet.

## Source attribution retracted

Fresh access to the pinned [raw source](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
and [HTML source](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c)
confirmed that set_add_entry skips dummies, has no freeslot register or extra
sentinel test, and inserts at the terminating unused slot. Its query INCREF
precedes probing; existing-key return performs DECREF. The missing-key prefix
updates fill and used, then key/hash, before its guard/resize path.

The previous NATIVE_INTEGER_ADD_PROBE_REVIEW.md attributed a freeslot/extra-read
variant to this pinned function. That attribution was wrong. All49 prior roots,
their source bytes and immutable audit evidence remain preserved as proofs of
the alternative formal model. They do not close pinned add source fidelity.
The earlier unused-write/resize kernels are consistent with this pin; they
need no invented dummy-reuse outcome. No original manuscript/prototype changes
are needed for this correction to the agent's source attribution.

Four source-scoped runtime flags are retracted:

- native_integer_add_nonmatching_extra_sentinel_read_payload_proved;
- native_integer_add_last_dummy_across_partial_outer_rounds_proved;
- native_integer_add_terminating_probe_and_selected_target_derived;
- native_integer_add_dummy_reuse_counts_and_four_event_byte_packet_proved.

The matched rich adding=true controls and integer equality remain valid;
their preceding flag is preserved. Every other preceding Boolean is preserved,
including false whole-runtime/ABI/source-binary and paper completion flags.
RUNTIME_ENVIRONMENT.json records the exact correction, preserved variant,
four retractions, primary URLs and audited witness roots.

## Audited refutation witnesses

[SourcePinnedIntegerAddCorrection.lean](LNF/Reducible/SourcePinnedIntegerAddCorrection.lean)
constructs the same eight-slot table with a dummy followed by unused slots.
The literal probe reaches index1 after visiting[0,1]; the variant remembers
index0 and selects it for insertion. The resulting fill is2 versus1. From
ordinary owned sentinel observations, both entry traces are constructed:
the pinned episode has two reads, the preserved variant three. These kernel
witnesses establish the concrete target, metadata and trace differences.
They refute the attribution, without deleting any prior proof or finite evidence.

## Correct pinned entry/scans/probe

[SourceNativeIntegerAddCurrent.lean](LNF/Reducible/SourceNativeIntegerAddCurrent.lean)
implements the actual pinned entry paths and adding=true rich controls.
Only actual matched nonidentity operands require temporary-reference/dispatch
fields. Pointer identity returns before that acquisition. In particular,
outer query INCREF requires only its real single increment room; there is no
fictitious requirement to acquire the query again as a temporary matched key.

[SourceNativePinnedIntegerAddProbe.lean](LNF/Reducible/SourceNativePinnedIntegerAddProbe.lean)
constructs exact partial scans and complete wrapped rounds from current
initial physical data and ordinary unused space. Actual initial mask and
per-round table reads remain; dummies are skipped. Native current-table and
source-array projections agree. Termination is internally derived at most
13+capacity rounds,10*(13+capacity) positions; comparisons are at most positions.
The payload is at most1+rounds+sum actual visited weights, retaining integer digits.

## Derive the acquired current heap

[SourceNativeIntegerAddQueryFrame.lean](LNF/Reducible/SourceNativeIntegerAddQueryFrame.lean)
frames ordinary current scalar/thread/Boolean/dispatch/integer/table fields
through the actual query counter store. Physical input is interval geometry,
initialized owned observations and normalized integer data; no desired post-
acquisition field, whole frame or output certificate is supplied. Distinct
aligned key/query counters are internally proved disjoint. Only nonidentity
rich keys need held count fields, which preserve their original values/room.

The query and all stored integer values decode from the actual acquired byte
heap to the original values. Table raw words and decoded contents therefore
survive the real query INCREF, without an arbitrary objectValue/equality oracle.

[SourceNativeIntegerAddQueryProbe.lean](LNF/Reducible/SourceNativeIntegerAddQueryProbe.lean)
executes the query INCREF, constructs its held current fields internally and
then constructs this SAME pinned probe. It retains acquired count at probe
exit. Query semantics still use the original initialized integer value.
Existing-key actual DECREF restores the original byte heap. Initial positive
count proves the suffix has no zero-reference deallocator handoff.

## Existing return and missing mutation

[SourceNativeIntegerAddQueryTerminal.lean](LNF/Reducible/SourceNativeIntegerAddQueryTerminal.lean)
projects existing return into the actual word reference operation with
deallocator=false. Every missing outcome composes the actual six-event virgin
mutation prefix on the acquired heap. It frames the query counter through
those stores and derives retained count/ownership in the resulting byte heap.
Initial stored-count/allocation/metadata invariants derive signed fill/used
increment room. The ordinary existence theorem constructs acquisition/probe
and both conditional terminal episodes internally, with no completed probe,
held fields, callback no-op, return, desired target/frame/budget/output input.

| Packet | Ordered atomic/byte payload upper bound |
| --- | --- |
| Query acquisition plus complete pinned probe |3+rounds+visited weights|
| Existing-key reference return |5+rounds+visited weights|
| Missing-key virgin mutation prefix |9+rounds+visited weights|

Active weight is37+2*abs(initial integer size); empty/dummy weight37. Only
visited positions are charged, including revisits. The relaxed current-thread
load and all digit/reference/control phases remain ordered. These bounds
cover payload operations; arithmetic/control/call/machine costs remain separate.

## Scope, remaining work and audit

The virgin packet ends before guard/resize. Its final aligned-word projection
uses the preserved initial object-value view; current post-mutation byte
decoder/storage/graph readiness still needs the appropriate object-range frames.
This projection is not silently promoted to that stronger invariant.
Normal non-null integer, no-USE_STACKCHECK/recursion-room/count-room profile,
conditional runtime/type/code/atomic/layout bindings and frozen represented
table inputs remain explicit. Hash/placement/type, general/Unicode/restart/
error/deallocator/query cleanup, GIL/concurrency/ABI/vendor/compiler/source-
binary/library/machine/full runtime and augmented finite/GC rows remain open.
All prior seed/header/later-stage/root/LCA/sort/snapshot/transaction/DFS/cache/
backend Delta, consistent d/arithmetic/correctness/corrections and empirical
gates remain. Both papers incomplete:55 reducible and110 irreducible unfinished.

Six modules/50 public roots are registered. Only four cost rows gain appended
roots/remaining text, every status and other183 rows stay. Prior sources,
axioms, manuscripts, prototypes, checker/tools/compiler and resource guards
are preserved. Four precisely named source flags are retracted on primary/
kernel evidence; the supplementary comparison explicitly checks that exception.
The original checker is unchanged. Final focused witness composition passed498
dependencies, including the corrected ordinary terminal existence theorem.

Workspace full unchanged guarded audit passed at 2026-10-07T13:24:25.393509+00:00 with567 Lean sources/5268 declaration roots. All50 new public roots use only accepted logical axioms; all5218 preceding root axiom sets and prior Lean sources remain preserved, except appended imports/audit roots with original byte prefixes intact. Exact six new sources and current source/claim/paper hashes match the report and pinned compiler commit. Only four cost rows gain appended roots/remaining text; other183 rows, metadata and every status remain unchanged. All24 protected inputs and every path outside the allowed proof/bookkeeping set remain unchanged. Inventory/ledgers and original checker, hard-quota and source-stability guards pass. The supplementary comparison verifies exactly the four documented source-flag retractions on primary/kernel evidence, preserving the matched-rich flag and every other preceding Boolean. Both paper flags remain false. Fresh independent immutable checkpoint required.

Periodic in-progress snapshot2547dd4b6fc6 caught an unfinished query-return
list-length normalization and correctly failed compilation. Its failure stays.
The registered corrected state requires fresh full/immutable audits.

NEXT: derive current post-mutation integer decoder/storage frames, compose the
actual virgin guard/resize driver with SAME acquired query/pinned probe and
supported stored-call/graph histories, then actual hash/placement/types and
augmented finite/GC rows and every remaining reducible-first/full-paper gate.
The Goal stays active. The freeslot variant is excluded from pinned fidelity.


Independent immutable checkpoint 20261007T133208Z-c47ca6d64be5, commit c47ca6d64be566105eff031542922448a4a3113b, passed at 2026-10-07T13:32:15.899734+00:00 with567 sources/5268 roots, atomic capture and every full original checker constraint. All50 new roots and the exact documented source-attribution correction are independently preserved in the audited snapshot. Prior5218 kernels/source bytes remain; four incorrect source flags are retracted and all other preceding Booleans remain. Previous in-progress query compilation failure remains preserved. Both paper flags false. Trusted Stop captures final turn documentation.


## Current pinned virgin mutation and guard

The next current-decoder stage is now proved in four modules/23 roots. Initial integer payload ranges frame actual size/digit bytes through the same virgin stores; the resulting stored table uses its current heap decoder. The saved-mask guard retains one fill read, followed on resize handoff by both used reads. Initial allocation bounds derive signed room. See [PINNED_INTEGER_ADD_CURRENT_MUTATION_REVIEW.md](PINNED_INTEGER_ADD_CURRENT_MUTATION_REVIEW.md) for exact theorem premises and remaining resize, current graph, hash/type and runtime limits. Both papers remain incomplete.
