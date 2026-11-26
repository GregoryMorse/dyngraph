# Native current-word next and constructor interleaving

Baseline: immutable checkpoint 20261007T024024Z-e8be5ae76c35,
commit e8be5ae76c350b805d200e0bc487c581a94a2fd7: 439 sources/4337 roots.
Previous turn was verified progress (40 payload-birth/constructor roots).
Lean 4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

## Source reviewed

Re-read the immutable primary
[CPython setobject.c](https://raw.githubusercontent.com/python/cpython/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c),
setiter_iternext and set_iter, through web tools. The key test short-circuits
NULL before dummy comparison; active return reads the key again. Current set
used/table/mask precede scanning. Position advances to i+1, including exhaustion;
iterator pointer/counter writes, creation and refcount/GC actions are separate
from the key-loop body proved here. No full source blob digest, installed vendor
binding or new finite ABI observation is claimed.

## Current heap and key loop

SourceNativeSetNextKey expands actual owned initialized key reads, with one
source key expression for NULL, two for dummy, three for the active return.
Each path gives NativeOwnedMemoryRun on that SAME heap and read count between
inspected slots and three times inspections. Exhaustion reads no out-of-range
slot. NativeSetKeySuffix is the decoded physical cursor interval. Its initial
words and payload validity come from actual stored table fields and heap values;
head/tail partition and native loop existence are derived. Hash/cache words
are not runtime key-loop reads. Native representation includes their earlier
stored invariants, separately from this scan's actual read events.

SourceNativeGraphNextFrame derives outgoing/incoming receiver distinction from
graph reference uniqueness, including self-loops. SAME native pred-call effects
preserve outgoing object/table words, descriptor and readiness on the result
heap. Those internally derived frames transport the physical cursor suffix;
a desired frozen output/table/frame is not supplied as an existence premise.
Normal calls derive full current client readiness for another scan.

## SAME scan/add rows, outer loop and births

SourceNativeGraphNextRow reads current used/table/mask before each key loop.
Each yielded key is immediately followed by the SAME current native pred add.
An add failure keeps its actual partial write and stops before another scan.
SourceNativeGraphNextRowWork obtains the initial cursor interval from actual
succ dictionary reference, object record and current native stored fields.
It neither supplies a completed iterator nor precomputes a runtime list. Ghost
suffix/drop equations denote indexed array positions. Projected NativeGraphCallRun
has those SAME result, allocator responses, actual source events and costs.

SourceNativeGraphNextNested begins each row from its actual CURRENT receiver
fields. Normal row effects derive readiness and unchanged outgoing records for
later rows. Failure stops before another vertex. SourceNativeGraphNextConstructor
starts this body only from the SAME previously constructed incoming-object
birth prefix. Failed object payload allocation starts no scans/adds. Normal
complete output derives key in pred[node] iff key is enumerated and node is in
its original succ[key]. All outcomes preserve outgoing records, native/source
binding and shared separation, and project to the existing SourceGraphSetRun.
The failed object birth has no fabricated API event; its caller stop is distinct
from a represented failed set add.

## Derived charges and scope

For n enumerated vertices, m original successor-key entries and C the sum of
original enumerated outgoing allocated capacities: body slot inspections <=C,
key word-expression reads <=3*C, set-next calls <=m+n, outer dictionary-next
APIs <=n+1. Current used/table/mask contribute three word expressions per actual
set-next chunk. Chunk/event/cost counts agree; failed add has no subsequent
exhaustion call. These source expression/API charges do not assert emitted
machine loads, instruction timing or constant-time hash/library operations.

This closes the conditional aligned-word attached/stable iterator scan BODY
and its native constructor call interleaving. Iterator object payload ownership,
si_set/si_used/si_pos/len initialization and reads/writes, saved-used guard and
sticky mismatch, detached-next, detachment/release/refcount/GC/type/exception,
iterator creation/allocation failure and native dictionary slot/error semantics
remain open. The current body cursor and attached/stable protocol are interfaces;
actual iterator fields are the next job, not inferred from the body proof.
Callback/dynamic values, allocator metadata/library/byte/compiler/installed ABI/
vendor/binary, integer/hash/equality/machine and full implementation remain open.
Existing broad physical flags and every paper/claim status remain unchanged.

NEXT: actual owned iterator payload initialization and guards/cursor/len/pointer
writes, creation failure and detachment, preserving SAME shared heap and scans.
All remaining whole-paper correctness/arithmetic/backend/later-stage/empirical
work remains; reducible first and the Goal stays active.

## Audit

Full unchanged guarded audit passed at 2026-10-07T03:07:44.682817+00:00 with 445 Lean sources and 4381 declaration roots. All 44 new roots use only accepted logical axioms; all 4337 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. Current source/claim/paper hashes and pinned compiler commit match. Only four cost rows gain roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. All existing runtime booleans and both paper flags remain unchanged and incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.


Native iterator payload/field row batch: twelve modules register 82 roots. Fresh six-word client payload allocation and literal initialization derive current saved used, position zero, length hint and set pointer. NULL and changed-size/sticky guards are actual loaded paths. Cursor and length writes precede the final active key read; exhaustion writes the advanced cursor then NULL set pointer. Ordinary current fields derive a stable physical cursor, which SAME pred adds preserve on the updated shared heap, including self-loops. Finite rows allocate from actual current graph references, stop before scanning on payload creation failure, and stop before a later scan after failed add while retaining its write. SAME source-call projection, event/cost counts, next API count <= suffix keys+1 and inspections <= original suffix capacity are proved. This is conditional aligned-word CLIENT field/payload work; native GC allocator/type/header/refcount/exception/dictionary/byte/compiler/full runtime remain open. NEXT: all-outcome row fields/ownership/binding and normal readiness/detachment, literal word-expression costs, then actual iterator-created outer constructor and lifetime cleanup. All remaining full-paper obligations persist; existing runtime booleans, all row statuses and both paper flags are unchanged. The Goal stays active. See [NATIVE_SET_ITERATOR_REVIEW.md](NATIVE_SET_ITERATOR_REVIEW.md).
