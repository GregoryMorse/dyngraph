# Set allocation, mutation history and probing

## Reference and proof scope

This batch extends `PYTHON_SET_ITERATOR_REVIEW.md` using the same upstream
CPython 3.9.25 release commit `0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847`.
The primary routines were inspected in
[Objects/setobject.c](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Objects/setobject.c),
with the entry/count/mask layout in
[setobject.h](https://github.com/python/cpython/blob/0bbaf5de9744ae1acea3e2c9ad2257d1cc68e847/Include/setobject.h).
Resize starts at eight and doubles past `minused`. Discard marks a found
entry dummy, decrements used and retains fill/capacity. Addition to an
unused entry updates both counts, tests the fill/mask guard, and requests
twice or four times used for resizing. Lookup checks a short consecutive
window, then shifts perturb by five and advances its masked index.

The installed vendor-source/patch binding and complete source-blob digest
remain unverified. The models below describe source arithmetic, metadata
projection, frozen-key control and explicit API counts. They do not prove
whole CPython heap/interpreter/machine runtime or substitute a different
container implementation. All four existing cost-row statuses remain unchanged.

## Allocation loop

`PythonSetAllocation.lean` follows the literal doubling guard. A decreasing
measure is proved from positive candidate size; neither termination nor an
allocation bound is supplied as a premise. The result exceeds the minimum,
is at least the starting size, equals the starting size times a power of two,
and is bounded by the maximum of the starting size and twice the minimum.
For the eight-slot start, size is at most `8 + 2*minimum`. The actual add
minimum is internally bounded by four times used, so its allocation size
is at most `8 + 8*used`.

The pair also counts doublings. These mathematical integer-loop results
still require a machine-word and successful-allocation realization. Memory
failure, pointer allocation, rehashing, reference counts and GC are not
charged by this result.

## Mutation and computed historical peak

`PythonSetMutation.lean` proves the found-discard slot write at its actual
decoded index. Its before/after table partition retains every other slot.
Allocated length and filled count stay unchanged; active-key count drops
by one. This is the found-entry branch; finding that index through lookup
and matching its object/heap identity still require the complete refinement.

Metadata branch events retain the actual guard and count updates. They
are event tags from a successful empty-constructor/add/discard history,
not an input bound on density or time. The computed walk records final
metadata and the maximum used count across all its states. Capacity is at
most `max(initialCapacity, 8 + 8*computedPeak)`. An empty eight-slot start
therefore derives `capacity <= 8 + 8*computedPeak`.

Used/fill/capacity validity is preserved, and fill remains below capacity.
The slot-count lemma derives an unused entry from that strict inequality.
Thus unused-slot existence can be derived from matched history metadata,
rather than assumed as a wanted lookup termination certificate.

`SourceSetCapacityHistory.lean` records the ordinary matching of current
physical table length, active count and filled count to the computed final
history metadata. Complete graph-object lifecycle and branch/lookup/rehash
realization are not established by that representation. Copy/merge/clear,
snapshot rollback, allocation failure and other constructor paths also need
their literal history refinements before claiming complete prototype coverage.

For represented histories, let `P` be the sum of their computed peak used
counts over the CURRENT registry. The capacity sum is at most `8*n_current + 8*P`.
BOTH actual first-rehang TREE branches retain their same iterator
annotations and derive predecessor inspections at most

`(8*n_current + 8*P) * (d_current + 2)`.

Every legal parent/pop order, seedless repetition and final rejected query
prefix is preserved. The per-branch incidence/phase facts are derived by
the preceding actual-run proofs. No wanted cost, current-degree density,
accepted result or current correct oracle is supplied. This historical
bound is not asserted to equal the manuscript's complete graph-size runtime
bound. Relating it to actual lifecycle/update parameters remains an obligation.

## Partial lookup and literal word updates

`PythonSetProbe.lean` expands a window to ten consecutive positions when
the complete window fits, and one position otherwise. The source's index
stays at the window start while its entry pointer advances. Every inspected
position is in range. The 64-bit no-overflow lemma validates the window
guard addition for a signed-size-range index.

The stable-key slot test retains empty/dummy distinctions, cached-hash
comparison, identity shortcut and equality API call. An actual block trace
is an exact prefix; a return includes the last tested position and its test
result. A complete finite outer run has at most ten slot inspections per
ACTUAL round, and no more equality calls than inspected slots. Its address
bounds are internally preserved. Equality's concrete integer implementation
and cost, valid-hash protocol, object types, identity/value/cache consistency,
and callback/heap frames remain explicit physical realization obligations.

The update uses literal right shift, wrapped word arithmetic and AND mask.
For a power-of-two table fitting the word, a theorem derives its mathematical
modulus form; no alternative probe schedule is substituted. Perturb equals
the initial word shifted by five times the round count. It is zero after
thirteen updates for a 64-bit initial word, after which the index update is
`(5*i + 1) mod capacity`.

The finite-run relation does NOT supply a round budget, existence theorem
or complete lookup termination. Full-period coverage of that affine update
is the next mathematical job. Once derived, the unused-slot facts can give
literal lookup existence and an outer-round bound. Found/missing lookup,
successful add/discard/rehash, actual graph histories and integer hash/equality
costs must then be linked through the same physical source states.

## Verification

Four modules register 66 new public roots. Focused guarded builds passed for
`PythonSetProbe` and through `SourceSetCapacityHistory` (293 dependencies).
The full original guarded checker passed under Lean 4.35.0-rc3 on 2026-10-06
at 19:16:20 UTC with 357 sources and 3423 roots. All 66 new roots and prior
correction roots are included, with accepted axioms only. Inventory and
both ledgers agree. Four cost rows gain only proof roots and scoped remaining
work; all 183 other rows, statuses and original binding/manuscript hashes
are preserved. No algorithm, manuscript or checker input was changed.
Both paper-completion flags remain false; the persistent Goal stays active.

Subsequent full-period/lookup-termination batch: `PythonSetProbePeriod`, `PythonSetProbeTermination` and `SourceSetProbeLookup` register 40 roots. Computed geometric divisibility and exact return times derive full-period coverage of the SAME zero-perturb `(5*i+1)` schedule modulo power-of-two capacity. The result binds to the actual wrapped source states after thirteen warmup updates, deriving lookup existence and EVERY frozen-key run's round/slot budgets `13+capacity` and `10*(13+capacity)` without a supplied quota or accepted output. Exact terminal unused/active entry and last tested index are retained. Ordinary SAME-array/matched-history metadata derives unused space, safe reads/window guard and per-lookup peak bounds `21+8*peakUsed` rounds and `210+80*peakUsed` inspections. The source-control full-period/outer-quota/termination gap is closed. Concrete placement/cache/identity/type/hash/protocol/equality/heap/callback/vendor and full runtime/caller realization remain open; no constant-time lookup or paper status is promoted. Focused and full original guarded verification passed with 360 sources and 3463 roots, accepted axioms only and matching current Lean/claim/paper digests. Four cost-row statuses and both paper flags remain unchanged. Next: actual terminal-index slot updates and placement/key/cache/rehash/history invariants, then concrete integer hash/equality and remaining runtime charges. See [PYTHON_SET_PROBE_TERMINATION_REVIEW.md](PYTHON_SET_PROBE_TERMINATION_REVIEW.md).
