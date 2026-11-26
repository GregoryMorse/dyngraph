# Native set word memory and embedded scratch review

## Inputs and source boundary

This continues the existing decoded set tables, stored counters, mutation histories
and actual graph receiver traces. The heap is a ghost aligned-word projection of
memory. Inputs are ordinary live allocation/stack ranges, aligned bounded subviews,
stable object values and valid hashes, under the explicit non-trace eight-byte
pointer/hash/ssize ABI. No desired table/output, completed call/history or cost
certificate is supplied. Addresses may be reused after release; this batch reasons
about current live ranges and does not assume global permanent freshness.

The reviewed primary CPython 3.9.25 revision is
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`:
[setobject.h](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/setobject.h)
and [setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c).
The header's two-word entry, mask field, eight-entry embedded storage and weakref
field motivate the explicit conditional layout. The upstream min-reset helper and
embedded dummy-purge resize prefix motivate the two literal primitive sequences.
Installed source/binary equivalence is not established.

## Derived results

Six modules register 119 public roots, including the named membership decidability
instance. `NativeWordMemory` derives index/member equivalence, in-range byte
addresses, distinct indices, disjoint store/memset/memcpy frames and preservation
of 64-bit word values. These are memory effects, not substitute runtime loops or
constant-time cost claims. The primitive memcpy relation requires equal-size,
valid, disjoint live buffers.

`NativeWordOwnership` derives valid borrowed views from live owner provenance,
subview composition, current ownership and safety of owned primitive steps/runs.
Fresh allocation-range insertion requires disjointness from existing live ranges.
This is an allocation boundary, not a proof of malloc/free or reference counting.

`NativeSetEntryCodec` proves signed 64-bit cached-hash encode/decode round trips and
empty/dummy/active slot-word decoding. The active object-value/cache conditions are
ordinary input representation premises; dynamic value/type/hash/equality bindings
remain open. `NativeSetTableWords` derives stride-16 loads and key-before-hash
stores for the SAME actual `sourceSetProbeWrite` result, exact other-index and
other-buffer frames, blank-table memset and saved-copy entry representations.

`SourceNativeSetLayout` derives header, embedded-table and weakref subviews of the
25-word object; the table is a borrowed region inside its owner. Actual heap
fill/used/mask/table fields bind to `SourceSetStoredState`; native capacity is
mask+1, not an invented capacity field. Six explicit owned min-reset effects
derive the SAME `sourceSetStoredBirth`, with hash -1 and untouched refcount/type/
finger/weakref words. This helper proof does not establish full object creation,
GC initialization or successful allocator implementation.

`SourceNativeSetSmallCopy` derives the embedded dummy-purge prefix: copy the
original eight entries into separate live scratch, clear the aliased smalltable,
write mask/table, then fill from the actual stored used field. Used is unchanged.
Five explicit owned effects preserve heap word ranges. Scratch must be disjoint
from the whole object, which derives protection from both table clearing and
header writes. Scratch retains the SAME original entries while the new smalltable
is blank. Old used and blank array counts deliberately differ during rebuild;
count agreement cannot be imposed before all active entries have been reinserted.
The stored-field result requires an initialized observed `some used` word; the
function's `getD 0` is only a totalization, never proof of an absent C-memory read.
The owned runs record write/copy/clear effects, with native read/call projection
still open. These helpers model a selected prefix; the full branch guard, rehash and free
coordinator still needs its native heap projection.

## Finite host evidence

A read-only ctypes observation of one live owned empty set on Python 3.9.25 found
eight-byte pointer/ssize words, 64-bit hashes, a 200-byte set struct, table pointer
at object+64, fill=used=0, mask=7, hash=-1, a matching type pointer and sixteen zero
embedded words. No raw addresses were retained. Entry stride 16 is a conditional
header-layout deduction, not a separate allocation measurement.

The inspected local `/usr/include/python3.9/setobject.h` has SHA256
`9035b944aea0eb29c9ffc4490a2c34ea4d2747594766cdbd47ec7e66d61076f3`.
The observed fields and header agree with the explicit layout, but these finite
observations prove neither a universal ABI nor installed header/binary/upstream
source equivalence. No C compiler layout assertions were run.
`RUNTIME_ENVIRONMENT.json` records the exact observation timestamp/version/digest
and preserves every full native/runtime flag as false.

## Audit and next proof job

Focused guarded Lean verification passed through `SourceNativeSetSmallCopy` with
315 local dependency modules, including the owned execution proofs. All declarations
are registered in `LNF.lean` and `LNF/Audit.lean`. Full unchanged guarded audit passed at 2026-10-06T23:33:30.237995+00:00 with 394 sources and 3986 roots. Current Lean/claim/paper hashes match; all 119 new roots use accepted logical axioms only, and every preceding root retains its original audited axiom set. Original import/audit byte prefixes and preceding Lean sources are preserved; inventory/ledgers agree. Only four cost rows gain scoped roots/remaining text; the other 183 rows/top metadata and protected manuscripts/prototype/checker/toolchain/tools remain unchanged. Both paper flags remain false. The trusted Stop hook still performs the immutable checkpoint audit.
Only the four existing cost rows gain scoped roots/remaining text; statuses stay
unchanged and both papers and the persistent Goal remain incomplete.

Next: bind actual heap counter/table reads and native entry writes to SAME stored
add/discard calls, then compose full resize/rehash/free without demanding matching
counts at intermediate rebuild states. Native key-value/refcount/GC/callback/ABI/
source/binary and full graph lifecycle/constructor failure/copy/merge/clear/rollback,
concrete integer/type/hash/equality/casts, other containers, later stages/backend,
full corrected arithmetic, correctness and empirical provenance remain open.


Native lookup/mutation-prefix batch: six modules register 71 roots. Initialized owned reads and literal counter/key/hash writes derive SAME stored/array prefixes, signed-safe counters and protected storage frames. Native loaded-table probe control preserves actual indices, verdicts, positions, rounds and equality counts, with all executed words initialized/owned and bounded existence from ordinary inputs. All six stored-call branches derive native prefixes; allocation error retains its actual partial add, and successful resize remains a native handoff. Ordinary inputs construct decoded calls and native prefixes, with count/storage matching derived and conditional signed query-word encoding explicit. Full native resize/free/refcount/callback/GC/ABI/source-binary/integer/machine and whole-paper obligations remain open. See [NATIVE_SET_CALL_PREFIX_REVIEW.md](NATIVE_SET_CALL_PREFIX_REVIEW.md). No cost-row or paper status is promoted; the Goal stays active.
