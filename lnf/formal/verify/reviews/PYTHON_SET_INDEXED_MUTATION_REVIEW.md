# Indexed set mutation and logical lookup agreement

## Source and scope

The immutable upstream CPython 3.9.25 reference remains release commit
`0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`:
[Objects/setobject.c](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c).
The source was re-read for `set_lookkey`, `set_add_entry`, `set_discard_entry`,
`set_insert_clean` and `set_table_resize`. This release's ordinary add uses
the same frozen-key windows and hash/identity/equality decisions as lookup;
it inserts into a virgin entry without reusing a dummy. Discard changes an
actual found entry to dummy with hash sentinel -1. Existing-add and
missing-discard retain every slot.

The installed vendor-source/binary/patch binding remains unverified.
The new theorems concern the same finite decoded array and literal stable
non-Unicode object control. Lists represent memory contents and indexed
updates; list traversal is not substituted or charged as physical time.
Concrete integer hash/equality, pointer/heap/type/protocol, signed-to-unsigned
hash cast, callbacks, reference counts, allocation failure and machine runtime
remain separate obligations. No wanted cost or accepted whole output is given.

## Physical paths and actual returns

`PythonSetProbePlacement.lean` describes a physical no-hole route: a slot
lies in one of its hash's actual probe windows, every earlier window has no
virgin slot, and the earlier positions of the last window have no virgin
slot. This is an occupancy invariant of the actual layout, with the literal
wrapped index/perturb schedule retained.

A block that continues inspected every position and found no virgin entry.
A block that returns unused determines the exact split before that returned
slot. The complete actual run therefore derives a no-hole route for its
insertion position. No route, full-period assertion or output certificate is
supplied for that new position. Occupancy-preserving writes preserve all
existing routes. Finally, an actual lookup cannot return missing when its
matching stored key has a no-hole route: an earlier active hit returns true,
and the physical route prevents an earlier unused return.

## Literal indexed writes and counts

`SourceSetProbeMutation.lean` derives the returned index's array bound from
the exact terminal position of the SAME run. The unused branch is genuinely
empty; the found branch is an actual active entry with matching cache and
an identity or value hit. Its indexed write retains capacity and every
other slot.

An unused add writes the exact query object identity and hash. The active
key multiset gains one query, and both used and fill increase by one. This
is the pre-resize state, not an assertion that a requested resize already
completed. A found discard writes the dummy; the key multiset loses that
one actual entry, used decreases by one, and fill/capacity remain unchanged.
Existing-add and missing-discard leave the metadata unchanged.

The metadata transition for a non-resizing add is derived at its actual
guard. The source uses unsigned 64-bit multiplication for the fill/mask
comparison; `SourceSetProbeAddWordGuard` retains both modulo operations.
Its mathematical guard is derived only when both products fit. Valid
metadata and power-of-two capacity with `tableBits <= 61` derive those
product bounds internally. Larger signed-size-range tables, signed count
increments, allocation minimum products and allocation failures still need
their complete machine realization. No guard or checker was weakened.

## Lookup agreement and invariant preservation

`SourceSetProbeInvariant.lean` states ordinary physical invariants: every
active entry's cache equals its key's stable hash, its pointer decodes to
that key value, its physical location has the hash's no-hole route, and
active key values are distinct. Different objects with equal values are
permitted; pointer identity is not confused with value uniqueness.

An empty array establishes these invariants. Actual add writes preserve
cache/value matching and every old route; the unused run derives the new
route. Logical lookup agreement first derives that the query was absent,
so uniqueness is preserved. Discard introduces no new empty slot, which
preserves the other routes, and removing one active entry preserves
uniqueness. Existing and missing branches retain the invariants directly.

For every actual run, its result is true exactly when the query is in the
decoded key set. The identity shortcut's value agreement follows from the
ordinary object-value mapping; the found/missing verdict is not assumed.
Actual add/discard consequently implement union with and removal of exactly
the query value. Bounded lookup existence and agreement are also constructed
from the ordinary invariant, valid matched metadata, signed capacity range
and normal hash word. The lookup remains capacity-dependent, not constant
time. Equality calls retain their explicit API count and physical cost gap.

## Remaining work and audit

The same allocated table's invariants are now established from empty birth
and preserved across actual indexed ordinary add/discard writes. A resize
handoff must still be completed by the literal callback-free clean insertion
routine, blank-array allocation and serial re-insertion of every active old
slot, with dummy elimination and final fill=used. Complete graph-object,
copy/merge/clear/rollback histories remain unbound. The earlier historical
capacity result is not promoted to an unconditional whole prototype theorem.

Three modules register 58 roots. The focused guarded build passed through
`SourceSetProbeInvariant` (300 dependencies) under Lean 4.35.0-rc3. The full
unchanged guarded checker passed on 2026-10-06 at 20:11:10 UTC with 363
sources and 3521 roots. Every new root and prior correction root is included
with accepted logical axioms only; current Lean/claim/paper hashes match. Four cost
rows gain scoped roots without status promotion; all other 183 rows, original
paper/algorithm inputs and checker constraints are preserved. Both papers
remain incomplete and the persistent Goal remains active.

NEXT: derive `set_insert_clean` termination and its actual no-hole insertion
path without equality callbacks; prove complete resize/rehash key/cache/
placement/count preservation at the internally computed allocation size,
then bind actual graph-object lifecycles and concrete integer/runtime costs.

Subsequent clean insertion and complete rebuild batch: `PythonSetCleanInsert`, `SourceSetCleanInsert`, `SourceSetRehash` and `SourceSetResize` register 51 roots. The literal NULL-only scan has no equality callbacks; actual terminal writes retain cached keys/identities and derive no-hole placement. Every old memory slot is scanned, each active payload is clean-inserted into the SAME evolving fresh array, and unused space, complete existence, key/cache/placement/uniqueness/fill=used metadata and probe costs are internally derived at the computed allocation size. The embedded eight-slot/no-dummy no-op and both active-selection branches are retained. This closes the finite array/control clean-insert/rebuild/resize job; malloc/memset/alias/byte/signed/error/refcount/vendor/graph-history and concrete integer/runtime bindings remain open. See [PYTHON_SET_REHASH_REVIEW.md](PYTHON_SET_REHASH_REVIEW.md). Neither paper nor the Goal is complete.
