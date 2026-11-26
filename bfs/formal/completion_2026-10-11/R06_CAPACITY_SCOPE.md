# Controller capacity and represented buffers

This endpoint concerns the existing supplied-buffer functional resize
controller. It changes no controller or dictionary algorithm definition.
The source snapshots are in `R06_sources/`; the checked types and audit are
recorded in `R06_capacity_types.txt` and `R06_capacity_audit.json` after the
registration checks pass.

| Obligation | Endpoint |
| --- | --- |
| Actual live-count changes | `WordHashLiveCounts.erase_delta`, `put_delta`, `dual_erase_bounds`, `dual_put_bounds` |
| Actual scheduled migration progress | `WordHashLiveCounts.scheduled_put_laws`, `scheduled_erase_laws` |
| Growth/shrink entry and pre-erase margin | `WordHashCapacity.selected_density`, `unselected_margin`, `prepare_budget` |
| Invariant through actual controller execution | `WordHashCapacity.core_budget`, `step_budget`, `history_budget` |
| Exact represented array lengths | `WordHashBufferFootprint.bank_exact` |
| Initialization and all repeated histories | `WordHashBufferFootprint.initialized_history` |

The invariant requires bucket count to equal packed-data capacity. In single
mode, capacity is at most `4*(live+2)`. In active mode, old capacity is at most
`2*newCapacity+1`, and
`3*newCapacity+2*oldCount <= 8*(oldCount+newCount+2)`.
These conditions are derived from a bank initialized with raw array lengths
`4,4,4,16`, and preserved through actual preparation, edits, scheduled
migration, retirement, and arbitrary rejected or accepted supplies. The
initial word-width condition is `26 < 2^width`.

The stronger single-bank pre-erase margin is essential: the single density
inequality alone need not survive an erase. Actual target selection supplies
that margin or enters migration before the edit. When migration remains
active, its source loses at least four entries; a dictionary erase decreases
the total live count by at most one. Disjointness of the two banks proves the
latter fact. The numerical progress inequality then preserves active density.
When the old source becomes empty, the pre-step inequality instead derives
the single-bank bound directly.

A represented bank has exactly `3*buckets+4*capacity` array elements. Summing
both banks during migration yields a uniform bound of `64*(live+2)` elements
at controller-returned states. These are `Word width` elements, not measured
bytes or CPython allocations. The ghost record lists and scanning projection
used in the correctness relation are not counted as executable buffers.

This endpoint does **not** prove physical allocation, disjoint ownership,
physical release on retirement, hash closure storage, array headers or
copy-on-write copies, recursive-call space, transient allocations, or a
simultaneous execution peak. Arbitrary rejected external supplies are inputs,
not bounded owned storage. The controller still takes raw supplies; a real
allocator must construct valid disjoint buffers and account for its work and
space. Full work, expected time, whole-update/Python refinement, fresh
whole-source verification and final CI remain separate obligations. R06 and
whole-paper verification remain open.
