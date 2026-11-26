# Literal clean insertion and complete resize rebuilding

## Reference and physical boundary

The immutable CPython 3.9.25 reference remains commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`:
[Objects/setobject.c](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c).
The previously inspected `set_insert_clean` and `set_table_resize` bodies
are expanded below. The installed vendor-source/patch/binary binding is
unverified; complete machine and heap runtime is not claimed.

Arrays denote actual slot contents. Indexed list reads/writes represent
memory access; no list traversal is substituted or charged. Rebuild uses
the old entries in their actual memory order, not an alternative logical
key iterator. Every copied active entry retains its existing key pointer
and cached hash; the hash is not recomputed by clean insertion.

## Callback-free clean insertion

`PythonSetCleanInsert.lean` defines the literal NULL-only scan and its exact
first-empty prefix. Non-NULL entries, including dummies, continue the scan.
It uses the same up-to-ten-position windows and wrapped right-shift/index
updates as the source. No hash/identity/equality decision or callback is
performed by this routine.

The NULL-test projection erases nonempty payloads solely inside the proof.
Its scan equality connects the actual dedicated clean-run relation to the
already proved period/termination lemmas and zero comparison count. The
physical table and insertion routine are unchanged. Every actual clean
run ends at its last inspected empty position, has safe indices, derives
the no-hole placement route, and is bounded by `13+capacity` rounds and
`10*(13+capacity)` slot inspections. Existence follows from the internally
available virgin slot, not an accepted insertion/output certificate.

`SourceSetCleanInsert.lean` binds that terminal position to the SAME actual
array write. Capacity and every other slot are retained. The exact supplied
key, pointer and cached hash are written. Used/fill increase by one and
the key multiset gains exactly that key. Empty birth has no dummies;
clean writes preserve this property. Fill equals active count exactly
when the array has no dummies. Ordinary key/cache/object/no-hole and unique
key invariants are preserved; the rebuild caller derives freshness below.

## Every old slot and remaining-space induction

`SourceSetRehash.lean` expands the full old-array traversal: each NULL or
dummy is skipped, and each actual active entry runs clean insertion and
then writes its exact pointer/cache into the evolving new array. All old
memory positions are visited in order. The full trace counts old slots,
clean-probe slots and clean-probe rounds separately.

Starting with a blank array whose size exceeds the original active count,
every intermediate active count plus the remaining old active count stays
below that size. This derives a virgin slot and constructs each next actual
clean run. No intermediate space, successful whole rehash, final contents
or desired work budget is supplied as an output certificate.

Every actual complete trace preserves allocated length and derives a key
permutation between final keys and the initial-new plus all old active
keys. Original cache/object-value validity, actual no-hole placement and
unique values propagate through the trace. Freshness of the next key is
derived from uniqueness of that combined physical input, not assumed for
each insertion. A blank start therefore derives final fill=used and no
dummies. Old scans equal the entire old capacity. Rebuild rounds are at
most `oldUsed*(13+newCapacity)`, and clean-probe inspections at most
`oldUsed*10*(13+newCapacity)`.

The source's optimized old-copy branch checks only non-NULL when fill=used.
The count theorem derives that no old entry is dummy in that branch. The
dummy-purging branch's literal predicate and this optimized predicate are
proved to select exactly the same active entries under their actual guard.

## Computed resize coordinator

`SourceSetResize.lean` uses the existing literal doubling loop's computed
size; no wanted new capacity is supplied. A normal nonnegative signed
`minused < 2^63` derives at most 63 table-index bits. The caller's ordinary
request `used <= minused` and computed size `> minused` derive all remaining
space needed by the rebuild.

If the computed size is eight, the old table is embedded, and fill=used,
the source returns unchanged. Otherwise the array/control model creates
the fresh blank contents and expands the complete rebuild. Both large-
and small-table rebuild cases are retained. Embedded layout means the
old array has eight entries; this ordinary layout input derives the no-op
result's computed capacity too.

Every result preserves the original key multiset and the key/cache/object/
placement/uniqueness invariant, has exactly the computed capacity, and has
valid final metadata `(computedSize, oldUsed, oldUsed)`. Every actual trace
has at most the full old capacity's scans plus the derived clean-probe
bounds. For the literal add minimum (two or four times used), rounds are
at most `used*(21+8*used)` and clean inspections at most
`used*(210+80*used)`. No constant-time or average hash assumption is made.

The logical blank/rebuild construction does not prove physical malloc,
memset, embedded small-copy alias frames, byte-size/signed products,
allocation failure, reference counts or GC. Those require the concrete
heap/allocation realization. The model keeps the old array frozen during
rebuild; proving the source's actual small-copy/ownership frame is open.
Concrete integer hash/equality/casts/type/valid-hash protocol and complete
graph-object/copy/merge/clear/rollback lifecycles also remain unfinished.

## Verification and next job

Four modules register 51 roots. The focused guarded build passed through
`SourceSetResize` (304 dependencies) under Lean 4.35.0-rc3. The full unchanged
guarded checker passed on 2026-10-06 at 20:34:04 UTC with 367 sources and
3572 roots. All 51 new roots and prior correction roots are included with
accepted logical axioms only; current Lean/claim/paper digests match. Four cost rows gain
scoped evidence without status promotion; all other 183 rows, original
paper/algorithm inputs and checker constraints remain preserved. Both
papers are incomplete and the persistent Goal stays active.

NEXT: compose actual ordinary add/discard branches and resized outputs into
physical mutation histories, deriving final metadata/history/capacity
matching rather than supplying it. Establish allocator/layout word/byte
bounds, then bind actual graph-object lifecycles and concrete integer,
container, interpreter and machine costs. All other paper completion gates
remain unchanged.

Subsequent stored-counter mutation-history batch: six modules register 77 roots. The literal PyMem_NEW guard retains rejection/failure and derives word ranges; SAME lookup/writes/resize compose into full request traces with a final allocation error and its actual partial write. C mask/used/fill fields are explicit: guards read stored counters and field writes are literal, with count/array matching derived from birth. Completed per-node histories derive the formerly assumed history representation and aggregate allocated-capacity bound. This is the finite array/stored-field/primitive-allocation-response model; graph/heap/ABI/refcount/vendor and concrete integer/copy/merge/clear/rollback bindings remain open. See [PYTHON_SET_STORED_HISTORY_REVIEW.md](PYTHON_SET_STORED_HISTORY_REVIEW.md). Both papers remain incomplete and the Goal stays active.
