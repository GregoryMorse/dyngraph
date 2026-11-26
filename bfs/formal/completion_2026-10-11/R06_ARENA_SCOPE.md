# Two-slot RAM arena and controller preparation

This endpoint supplies a concrete RAM ownership mechanism for one dictionary:
two finite-word registers hold the claimed bank capacities, and a memory
function maps finite-word addresses to finite words. Zero capacity means a
vacant slot. The lane starts are `1` and `1+7*limit`; only the prefix of length
`7*claimedCapacity` is owned. The configuration checks `14*limit+7 < 2^width`.

`WordHashArena.reserve` checks the requested capacity and selects an actually
vacant slot, or fails. `reserve_correct`, `reserve_available`, and
`reserve_rejected` cover its branches. `release_correct` covers clearing a
claim. Successful reservation derives the exact claimed-word increase;
release derives its exact decrease. Both preserve heap contents. The size
expression includes the two capacity registers. It does not count the full
unused lane ranges as owned memory.

`owned_finite`, `owned_disjoint`, and `vacant_empty` derive address safety,
non-overlap, and absence of ownership in vacant slots. Four heap slices
project a bank with array lengths `cap,cap,cap,4*cap`. The slices are
specification views, not executable `Array.ofFn` allocation.

`WordHashArenaSupply.prepared_reservation` connects successful reservation
to the existing controller's actual preparation. Its source representation,
claimed source capacity and heap image are pre-state assumptions. The result
derives a distinct destination slot, preservation of the source image, and
successful preparation with dictionary validity, editability and the capacity
invariant. It assumes no future destination representation. Initialization
uses arbitrary stale heap contents, whose safety follows from lazy bank
initialization. `reserved_initial` exposes that representation result.

`retired_normalization` connects a zero-source functional normalization with
release of the old RAM claim. `retirement_image` proves preservation of the
destination heap image. `store_frame` proves that a word store in one claimed
prefix does not change a query in the other.

This is not yet an end-to-end addressed dictionary implementation. The
controller's core still uses functional arrays, and its reads/writes have not
been refined to this shared heap. The lane capacity and word bound are
explicit configuration inputs, not yet derived from a graph's bounds. The
reservation definitions are not yet lowered to a full word-instruction cost
trace. Claimed RAM prefixes are not measurements of physical resident bytes
or operating-system allocation/free costs. Hash storage, global allocator
composition, all transient execution space, expected work and whole-update
or Python refinement remain open. R06 and whole-paper verification remain
unfinished; this endpoint does not replace any of those obligations.
