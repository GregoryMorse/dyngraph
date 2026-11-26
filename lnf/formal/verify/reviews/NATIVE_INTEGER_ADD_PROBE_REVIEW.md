# Normal integer add probing and selected dummy reuse

Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. Four modules/49 public roots.
Initial independently verified immutable Stop checkpoint:
20261007T120752Z-09d2526ec45e, commit
09d2526ec45e73a78eea644ecfbc7f408c541c89 (557 sources/5169 roots).
Previous turn: verified progress; all46 integer lookup roots passed immutable Stop.

## Source profile and provenance

The reference remains pinned CPython3.9.25 at commit
0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847,
[set_add_entry](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c).
This carries forward the preceding primary-source reviews in
NATIVE_ADD_KEY_REFERENCE_REVIEW.md, NATIVE_COMPARE_CONTROL_REVIEW.md,
NATIVE_ENTRY_TYPE_PREFIX_REVIEW.md and NATIVE_INTEGER_PROBE_REVIEW.md.
Fresh web retrieval failed with token_revoked; direct primary HTTPS retrieval
also failed DNS resolution. No fresh retrieval or binary provenance is claimed.

The normal nondebug add profile differs from lookup in three executed phases:
nonmatching cached hashes have an additional sentinel test read; encountered
dummies overwrite the local freeslot register; rich positive results use add's
early found controls. Stable zero comparison retains the original table/key/
mask checks. Debug assertions, general callbacks/restarts/errors and installed
source/binary/configuration remain separate obligations.

## Add-specific entry episodes

[SourceNativeIntegerAddEntry.lean](LNF/Reducible/SourceNativeIntegerAddEntry.lean)
constructs empty, dummy, active cache-miss, identity and matched rich paths from
initial owned bytes/words and the preceding ordinary integer profile. Dummy
and active misses append the actual cached-hash sentinel read. Active misses
retain signed valid cached hash excluding-1. Matched rich paths execute
adding=true temporary return controls, preserving the correct source order.
Every path agrees with the existing mathematical entry test on byte-decoded
integer values and has a genuine atomic/byte payload restoring its initial
heap. No lookup return trace is substituted for an add return trace.

The existing37+2*abs(size) active-entry weight still bounds matched episodes.
Empty/dummy weight37 is an upper bound; the additional miss read fits that
bound. Integer magnitude length is explicit. No machine/branch/local-register/
call cost is hidden in these payload weights.

## Partial scans and exact last-dummy state

[SourceNativeIntegerAddScan.lean](LNF/Reducible/SourceNativeIntegerAddScan.lean)
carries the actual local freeslot register through every visited entry. A
dummy updates it to that index; other entries leave it unchanged. Partial
scan answer, exact visited prefix and comparison count project to the existing
probe scan. Its final register equals the recurrence on that SAME prefix,
including repeated visits. The recurrence proves either no dummy was visited,
or a decomposition before++dummyIndex::after with no dummy in after.

Ordinary current initialized table/storage and integer data construct all
entries and partial scans internally. Ghost list indexing/recurrence is a
representation of physical entries/local control, not additional C traversal.
The sentinel equivalence proof connects valid decoded dummy selection to the
physical cached word2^64-1.

## Complete wrapped add probe

[SourceNativeIntegerAddProbe.lean](LNF/Reducible/SourceNativeIntegerAddProbe.lean)
retains the initial current mask read, one current table-pointer read per round,
every add-specific partial scan and the existing literal wrapped 64-bit advance.
Freeslot persists across outer rounds and is initialized toNULL. The exact final
register is derived from all actual visited positions, and its nonnull outcome
is proved to select the LAST visited dummy with a clean suffix.

Initial unused space and capacity at most2^63 derive termination internally.
Every completed represented run has at most13+capacity rounds,10*(13+capacity)
positions and comparisons at most positions. The native current table and
source-array projections agree. All visited indices and the selected insertion
target are inside the table. Missing-key target is the derived dummy if one was
visited, otherwise the terminal unused slot. No desired completed probe/scan/
comparator/return/freeslot/target/budget/output certificate is an ordinary
existence input; the logical termination run is derived and refined internally.

Payload length is at most1+rounds+sum of actual visited entry weights, with the
original final byte heap and ownership. Relaxed atomic current-thread loads,
integer digit scans and reference/control phases remain ordered in that trace.

## Derived dummy mutation and current payload

[SourceNativeIntegerAddTarget.lean](LNF/Reducible/SourceNativeIntegerAddTarget.lean)
proves the missing-key array write uses that derived target. Virgin insertion
increases fill and used; dummy reuse increases used and preserves fill. Both
insert the query into the array key multiset; existing-key outcome retains the
array. The preceding unused-write/resize kernels remain applicable to the
no-free-slot branch. Broad stored-call histories require a new dummy outcome;
the old unused-only branch is not silently relabeled as full add fidelity.

Dummy reuse has its literal four-event payload: read used, store used+1,
store query pointer, store encoded hash. Current header/table ownership and
the selected inside index construct the complete owned word run, its byte
realization and final aligned-word projection. Current physical table owned extent and ordinary metadata/count match derive
used+1<2^63. Word room, pointer/hash bounds and header/table separation prove used+1, unchanged fill
and the new physical pointer/hash words. No fill update or resize occurs in
this dummy terminal packet. The actual heap-restoring add probe composes with
that packet, adding four payload events. An ordinary existence wrapper derives
the probe internally and constructs the dummy write on its conditional outcome.

These are current payload/store results. Full query reference ownership and
post-mutation integer decoder/storage frames must still bind into the full
stored-call/graph history; the byte realization alone does not certify that
broader invariant or an installed source/binary.

## Remaining scope and audit

Outer query pre-INCREF must construct the current probe fields/packet on its
actual acquired heap. Existing-key DECREF, retained dummy/virgin insertion
ownership and complete no-free-slot mutation/resize/error outcomes must then
compose with this new trace and extend supported stored-call/graph histories.
Actual integer hashing/placement/membership and graph key types, general/
Unicode/reflected/NotImplemented/IsTrue callbacks, replacement/restart/error/
overflow/USE_STACKCHECK/deallocation/query cleanup, atomic/GIL/concurrency/
global/type/code/ABI/vendor/compiler/source-binary and arithmetic/control/
call/machine/full runtime remain. Augmented finite/GC-created rows and every
prior seed/header/later-stage/root/LCA/sort/snapshot/transaction/DFS/cache/
backend Delta, consistent d/arithmetic/correctness/correction/empirical gate
remain. Both papers incomplete;55 reducible and110 irreducible rows unfinished.

Four modules/49 roots are registered in LNF.lean/Audit.lean. Only four cost
rows gain appended roots/remaining text; every status and other183 rows stay.
Five scoped flags are added, all preceding booleans remain. Prior sources,
manuscripts, prototypes, tools, compiler and proof/resource/checker guards stay.
Focused guarded builds passed all modules; final dummy target with492 dependencies.

Workspace full unchanged guarded audit passed at 2026-10-07T12:28:47.958603+00:00 with 561 Lean sources and 5218 declaration roots. All 49 new public roots use only accepted logical axioms, including the signed used-room root. All 5169 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and every path outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker, hard-quota and source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Independent immutable checkpoint still required.

Periodic in-progress snapshot addbab0f62e2 caught unfinished dummy-sentinel
constructor-discrimination proofs and correctly failed compilation; failed
evidence remains preserved. The registered repaired state requires the full
original audit and a fresh independent immutable checkpoint.

NEXT: compose outer query pre-INCREF with this SAME current add-specific probe,
derive decoder/counter/ownership frames through actual acquisition, then
existing-key DECREF and dummy/virgin insertion/resize into complete supported
stored-call/graph histories. Continue integer hash/placement/type and augmented
finite/GC rows and every remaining full-paper gate. The Goal remains active.


Independent immutable checkpoint 20261007T123011Z-f00e5b4d6f93, commit f00e5b4d6f936c4673b5222fdc84deff6c225091, passed at 2026-10-07T12:30:18.801773+00:00 with561 sources/5218 roots, atomic capture and every full original checker constraint. All49 new roots are independently confirmed, including actual add sentinel/controls, last-dummy target, selected current dummy payload and signed used-room derivation. Previous in-progress target compilation failure remains preserved; current registered state passes unchanged guards. Both paper flags false. Trusted Stop captures final turn documentation.


## Source attribution correction: pinned add

The freeslot/extra-read add attribution above is retracted. See
[PINNED_INTEGER_ADD_SOURCE_CORRECTION.md](PINNED_INTEGER_ADD_SOURCE_CORRECTION.md)
for fresh immutable primary-source review, kernel target/metadata/read-count
witnesses and four source-flag retractions. The prior variant kernels and
immutable evidence remain preserved. Current pinned entry/scans/query INCREF/
existing return/virgin prefix are constructed separately; the preserved
unused-write/resize model remains applicable. Both papers incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T13:24:25.393509+00:00 with567 Lean sources/5268 declaration roots. All50 new public roots use only accepted logical axioms; all5218 preceding root axiom sets and prior Lean sources remain preserved, except appended imports/audit roots with original byte prefixes intact. Exact six new sources and current source/claim/paper hashes match the report and pinned compiler commit. Only four cost rows gain appended roots/remaining text; other183 rows, metadata and every status remain unchanged. All24 protected inputs and every path outside the allowed proof/bookkeeping set remain unchanged. Inventory/ledgers and original checker, hard-quota and source-stability guards pass. The supplementary comparison verifies exactly the four documented source-flag retractions on primary/kernel evidence, preserving the matched-rich flag and every other preceding Boolean. Both paper flags remain false. Fresh independent immutable checkpoint required.
