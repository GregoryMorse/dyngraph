# Thread pointer walk and matched integer entry composition

Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. Five modules/35 public roots.
Initial independently verified immutable Stop checkpoint:
20261007T105411Z-864dae6374c9, commit
864dae6374c93368fecbdd3ad0348a17346942ea (548 sources/5088 roots).
Previous turn: verified progress, all 42 rich-field roots passed immutable Stop.

## Actual getter and headers

The pinned internal getter calls _PyRuntimeState_GetThreadState on _PyRuntime
and uses a relaxed atomic load of gilstate.tstate_current. This path is a
global atomic getter, not TLS. The source requires the caller to hold the GIL
and permits a null getter result. See [current-thread getter](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_pystate.h#L45)
and [runtime gilstate fields](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_runtime.h#L23).

The thread prefix orders prev, next, interp and frame before recursion_depth.
The ceval structure starts with recursion_limit. Under the conditional
pointer8/int4 profile, thread interp/depth offsets are 16/32; runtime component
and interpreter ceval offsets remain ABI inputs. See [thread header](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/cpython/pystate.h#L44)
and [interpreter ceval fields](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_interp.h#L31).

Relaxed atomic access stays an explicit primitive. The pinned header has
multiple platform implementations; this batch certifies none of their machine
code. See [atomic interface](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/internal/pycore_atomic.h#L31).
The preceding reviews contain comparison, set prefix and reference provenance.

## Primitive and pointer-context kernel proofs

[NativeAtomicByteMemory.lean](LNF/NativeAtomicByteMemory.lean) retains a distinct
loadRelaxed event with live owned coherent eight-byte snapshot and alignment.
Library/lifetime/scalar operations lift without changing the atomic tag.
Append and validity proofs preserve actual effects and allocation lifetimes.
The primitive yields the observed bounded value and preserves the heap. It is
not implemented as successive scalar byte reads; atomic backend, concurrency,
GIL and machine semantics remain separate.

[NativeThreadRecursionContext.lean](LNF/NativeThreadRecursionContext.lean) derives
the current-word address from runtime/component offsets and performs that
actual relaxed load. The selected tstate determines depth at tstate+32.
After the increment, it reads interp at tstate+16, then uses **that loaded
interpreter** plus ceval offset for the limit read. Initial pointer observations
are framed through the real depth store. The ordered normal entry has five
events: atomic current selection, depth read/store, interpreter read and limit
read. Recursion room and signed safety derive from ordinary initial counter/
limit data. The non-null normal profile and initialized live views are inputs;
the getter itself has no invented null guard or error implementation.

[NativeThreadLongRichCompareBool.lean](LNF/NativeThreadLongRichCompareBool.lean)
replaces the earlier borrowed-field entry with this pointer-aware entry and
retains all dispatch, integer-body, Boolean INCREF, recursion leave, Bool
check and result DECREF phases on the SAME heap sequence. Its field projection
is proved and used for integer-equality semantics. Existence constructs that
projection internally from initial representations and geometry; no completed
field packet/getter/return is an existence premise. The full trace preserves
the new atomic load and the correctly ordered interpreter read.

## SAME set entry and callback

[SourceNativeSetThreadLongRich.lean](LNF/Reducible/SourceNativeSetThreadLongRich.lean)
frames current-word and interpreter-pointer observations through SAME initial
saved-table/startkey INCREF. All other callback fields are framed internally
through that store. The pointer-aware rich packet runs on the constructed held
heap and derives its restoration. Temporary DECREF then restores original key
count/heap; original controls have their own read-only atomic/lifetime payload.
All phases compose. Neither a callback no-op nor desired result/return-state/
frame/trace certificate is an initial premise.

[SourceNativeSetEntryThreadRich.lean](LNF/Reducible/SourceNativeSetEntryThreadRich.lean)
adds the literal matching-entry hash/key gate, pointer-identity exclusion and
first exact-Unicode type test. Ordinary initial hash/key reads, whole owned key
header, distinct operands, active non-dummy profile and integer/Unicode symbol
exclusion construct the prefix. Its actual table-loaded key is the SAME
acquired pointer and comparison operand. The query type is not read by this
short-circuit prefix; the subsequent rich dispatch reads it. After the derived
callback and temporary decrement, source lookup/add controls use original
owned table/key/mask fields and return found for integer equality, next otherwise.

The whole matched-entry packet has original final byte heap/count and a single
ordered allocation-preserving payload containing the actual relaxed atomic
operation. Zero/one code equals represented integer equality. Every header,
pointer and repeated field read used by these phases is retained.

## Event bounds and open binding

| Modeled packet | Primitive payload event bound |
| --- | --- |
| Current getter and normal recursion entry | 5 |
| Normal thread-aware integer rich EQ | 24 + 2 per magnitude digit |
| Set acquisition + rich EQ + temporary return/controls | 32 + 2 per magnitude digit |
| Matched integer entry prefix + rich EQ + return/controls | 37 + 2 per magnitude digit |

The atomic load counts as one interface operation. These bounds include the
previously missing current load and interpreter read. They remain payload
bounds; they do not certify atomic instructions, arithmetic/branch/call-stack,
allocator/library/compiler/machine or full source runtime costs.

Runtime/global addresses, component/ceval offsets, installed type/code-symbol
bindings, atomic backend, GIL/OS-thread association, concurrency, ABI/vendor
patch/compiler/source-binary correspondence are unfinished. No whole-runtime
flag is changed. The normal non-null/no-USE_STACKCHECK/recursion-room profile
does not cover null/error/overflow, other build branches, reflected/subclass/
NotImplemented/IsTrue/Unicode/deallocator callbacks or query-error cleanup.
Mathematical graph-key/entry decoder and integer hash/equality binding, whole
current probe/restart termination and augmented finite/GC-created rows remain.

## Audit and remaining work

Five precisely scoped runtime flags added; all preceding booleans remain.
Only four cost rows gain appended roots/remaining text. Other 183 rows,
top metadata and every status are preserved. Both papers remain incomplete;
the Goal stays active. Focused guarded builds passed all five new modules and
the final entry composition's 484 dependencies, without pending diagnostics.

Workspace full unchanged guarded audit passed at 2026-10-07T11:15:12.260093+00:00 with 553 Lean sources and 5123 declaration roots. All 35 new public roots use only accepted logical axioms; all 5088 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact five new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota/source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop independently audits the immutable checkpoint after this turn.

Periodic immutable snapshot b306e18338fb caught the in-progress final entry
proof before its constructor-pattern/list normalization repairs, and correctly
failed compilation. Failed evidence remains preserved. Current focused builds
pass; the unchanged full checker and fresh immutable checkpoint are required.

Next: bind this SAME entry/prefix/thread-aware packet to decoded current
integer object values and mathematical query equality, compose current-table
probing/whole lookup/add with termination and derived costs, then augmented
finite/GC rows. All global/atomic/GIL/ABI/source-binary and non-normal paths,
hash/type/dictionary/caller/global histories and every prior seed/header/
later-stage/root/LCA/sort/snapshot/transaction/DFS/cache/backend Delta,
consistent d/arithmetic/correctness/correction and empirical gates remain.
There are still 55 unfinished reducible and 110 irreducible rows.


Independent immutable checkpoint 20261007T111745Z-036c414c8608, commit 036c414c8608d384f8be90b0ae208dc7e698cbe0, passed at 2026-10-07T11:17:52.175687+00:00 with 553 sources/5123 roots, atomic capture and every full original checker constraint. All 35 new roots are independently confirmed. The prior in-progress entry compilation failure remains preserved; the current repaired, registered state passes every unchanged guard. Both paper flags remain false. Trusted Stop captures final turn documentation.


## Byte-decoded integer entries and normal frozen lookup

Four modules/46 roots in [NATIVE_INTEGER_PROBE_REVIEW.md](NATIVE_INTEGER_PROBE_REVIEW.md)
connect actual initialized integer size/digit bytes to every entry branch,
SAME thread-aware rich packet, exact partial scans and the complete normal
frozen lookup payload. Actual mask/table reads remain; ordinary initial owned
storage, integer fields/geometry and unused space construct terminating runs
internally. Bounds retain visited positions and integer digit lengths:
13+capacity rounds, 10*(13+capacity) positions and payload at most
1+rounds+sum(visited entry weights37+2*digits for active,37 otherwise).
No completed lookup/scan/comparator/return/budget/frame certificate is an
ordinary existence premise. Full add dummy/freeslot/extra-read and query
hash/placement/graph-type binding, general/error/restart/global/atomic/GIL/
ABI/source-binary/machine/runtime and all paper gates remain open.
Previous proofs, flags and every status stay preserved; both papers incomplete.

Workspace full unchanged guarded audit passed at 2026-10-07T12:05:45.123295+00:00 with 557 Lean sources and 5169 declaration roots. All 46 new public roots use only accepted logical axioms; all 5123 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. The exact four new sources match the report. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain appended roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and every path outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker, hard-quota and source-stability guards pass. All preceding runtime booleans and both paper flags remain unchanged and incomplete. Independent immutable checkpoint still required.
