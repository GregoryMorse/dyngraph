# Native set lookup and mutation prefix review

## Preceding checkpoint and ordinary inputs

The trusted Stop checkpoint `20261006T233501Z-fdc84d250844`, commit
`fdc84d2508449f7cc306d01569464608ff2fa75f`, passed with 394 sources/3986 roots.
The preceding 119-root native word/layout/scratch batch is preserved. This job
continues its SAME stored fields, table entries, lookup and decoded call histories.

Ordinary inputs are initialized native table/header words, current live allocation
and borrowed-view ranges, aligned bounded non-trace eight-byte layout, stable
object values and valid signed hashes. Source allocation and count invariants
supply unused space and derive counter signedness. Existing mathematical table
placement/key/hash/equality boundaries remain; concrete integer/protocol/callback/
installed-binary implementation is not inferred.

No completed output/call/history, desired bound, current oracle, accepted repair
or whole lookup certificate is a premise of the new existence results. Conditional
trace-lift results cover ANY actual existing kernel run, and ordinary-input
existence constructs those runs and the native prefixes together.

## Initialized reads and ordered effects

`NativeWordAccess` introduces observed owned reads interleaved with the existing
primitive writes. A read requires a live in-range buffer word equal to `some value`;
it preserves the heap and derives address/value bounds. A default value cannot
supply initialization. General chronological runs preserve heap word ranges.

`SourceNativeSetReads` derives fill/used/mask/table reads from the actual heap
representation and owns every read through a borrowed header. Embedded storage
ownership follows from the owner object; separately allocated tables use current
owned/disjoint ranges. Header/table separation is sufficient for the SAME writes,
including embedded table aliasing inside the object. Native entry loads derive
initialized owned key/hash reads and valid decoded entries from heap word bounds.
Mask+1 recovers capacity under the internally derived positive capacity. Used/fill
increments fit signed 64 bits from preceding ordinary allocated capacity/count
invariants; raw signed decoding of the nonnegative counters agrees.

`SourceNativeSetMutation` reads stored counters rather than rebuilding them from
arrays. Unused-add writes incremented fill, incremented used, then key and cached
hash. Found-discard writes dummy/hash, then decrementing used. Exact stored-state
and SAME indexed-array results, other-header/entry/allocation frames, unsigned
guard and add-minimum read projections are derived. The pointer/index is the SAME
returned lookup address. Totalized `getD 0`/Nat subtraction functions are not used
to prove absent reads or signed underflow safety.

`SourceNativeSetMutationOwned` constructs those chronological effects from
initialized physical inputs. Unused-add has two counter reads and four stores.
Discard retains the old key read before dummy/hash stores, reads the unchanged
used field and stores its decrement. The old-key observation is retained for the
later DECREF boundary; no destructor/callback action is erased or proved harmless.
The actual found lookup derives positive used and allocation/count bounds derive
the signed decrement identity. Heap word ranges and protected buffer words remain.

## SAME loaded-table lookup and every branch prefix

`SourceNativeSetProbe` transfers each literal probe window/scan/test/advance from
the preceding array to native loaded entries using pointwise equality only inside
the actual capacity. Returned index/verdict, executed positions, rounds and
semantic equality-call count are identical. Every executed slot has initialized
owned key/hash words; outside-range/default decoder values cannot be executed.
Unused space and bounded lookup existence follow from ordinary input allocation
and valid counts. Bounds remain rounds<=13+capacity, slots<=10*(13+capacity),
equality calls<=slots, not constant-time hashing or a complete machine cost.

`SourceNativeSetCallPrefix` derives the native prefix for each of all six existing
stored-call branches: existing add, unused stay, resize handoff, allocation error,
missing discard and found discard. Existing/missing branches have no table/counter
writes. Allocation error retains the pre-resize added key/counters. Successful
resize carries the same actual prefix into an as-yet-open native rebuild; its
final decoded result is NOT asserted to be the prefix heap. The same original
lookup cost components are retained for every represented branch.

Ordinary inputs construct decoded normal/error calls together with native lookup
and initialized owned memory prefixes. Prefix count/array matching and current
storage preservation are internally derived, including the growth handoff. Stable
count validity need not hold after a growth prefix (fill may reach capacity), and
counter/partial-array counts must not be equated during the later rebuild.
Conditional signed-hash query-word mapping is explicit modulo 2^64, with range and
valid-hash no-wrap proofs. It does not establish the integer hash function itself.

## Audit and remaining work

Six modules register 71 public roots. Focused guarded Lean verification passed
through `SourceNativeSetCallPrefix` (320 local dependency modules). Full unchanged guarded audit passed at 2026-10-06T23:48:28.894759+00:00 with 400 sources and 4057 declaration roots. Current Lean/claim/paper hashes and the pinned compiler commit match. All 71 new roots use accepted logical axioms only, and all preceding roots retain their audited axiom sets. Every preceding Lean source is preserved except appended imports/audit registration, whose original byte prefixes are unchanged. Only four cost rows gain exact roots/remaining text; the other 183 rows/top metadata and all protected manuscripts/prototype/checker/toolchain/tools/witness inputs are preserved. Inventory/ledgers agree and both paper flags remain false. The trusted Stop hook performs the immutable checkpoint audit after this turn. Only four
cost rows gain scoped roots/remaining text. No status, paper or Goal is complete.
All preceding Lean sources, claims, manuscripts, original witnesses/checkers/
resource guards/tools/toolchain and frozen baseline are preserved.

NEXT: native NULL-only clean insertion and active old-slot rebuild at computed new
storage; mask/table/fill staging with unchanged old used, embedded scratch alias,
allocation-error/free chronology and full stored resize/call history projection.
Derive final matching after the complete actual rebuild, never assume intermediate
partial counts match header used. Then native refcount/value/callback/GC/source/
binary and full graph lifecycle/constructor allocation failures/copy/merge/clear/
rejection rollback. Concrete integer hash/equality/type/protocol, other containers,
later stages/backend/correctness, full corrected arithmetic and empirical evidence
remain open. The underlying source references are the pinned revision recorded in
[NATIVE_SET_MEMORY_REVIEW.md](NATIVE_SET_MEMORY_REVIEW.md); no new installed-source
or universal ABI evidence is claimed.


Native clean/rebuild/resize-body batch: seven modules register 46 roots. Actual key-only clean scans and SAME pointer/cache stores lift every old memory slot, with initialized owned chronology and source/header frames. Literal computed-capacity staging/rebuild derives final heap fields/counts/arrays and native key-probe totals while used stays fixed during partial insertion. Live current storage/positive capacity and signed bounds are explicit/derived. Embedded old words are copied to separate scratch BEFORE alias clearing; its complete rebuild matches and the ORIGINAL old-malloc flag is false. This is successful aligned-word resize BODY BEFORE FREE; full no-op/allocation/release/call/refcount/callback/GC/byte/ABI/binary/machine and whole-paper work remain open. See [NATIVE_SET_REBUILD_REVIEW.md](NATIVE_SET_REBUILD_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.
