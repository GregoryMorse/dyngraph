# Corrected ordinary BFS proof rounds

The authoritative text is the corrected ordinary BFS manuscript. The
proof target is its layered appendix algorithm under the unit-dictionary
word-RAM model. The same graph, parent, position, and level interfaces are
reused where their invariants agree with the appendix.

| Round | Paper claims and obligations | Required result |
| --- | --- | --- |
| 1 | BFS:14, 18–20, 21 guard, 26 non-tree, S05.state and S06.deletion | State relation for vertices, tree, numbering and complete level ends. Compose the stored state with the unchanged insertion and non-tree deletion conditions. Establish the tree-deletion prescan's outside-distance and boundary-entry facts. |
| 2 | BFS:14, 18–20, BFS:21–25, BFS:revised:level_access, S05.state and S05.insertion | Verify the FIFO initializer and corrected initial parent interval. Then verify the two-queue layer sweep, including preservation through an emitted layer, eligibility and duplicate handling, and termination of the inner and outer loops. |
| 3 | BFS:26–30 and 37, S06.deletion and S06.histories | Derive candidate completeness from actual predecessor scans in the old subtree, including internal replacements. Prove the layered reattachment, stopping and reverse cleanup using actual returned buffers. Derive the joint invariant through arbitrary finite mixed histories. |
| 4 | BFS:08, 15–17, 32–35 and BFS:revised:accounting, S07 and S08 | Charge the actual loop visits and ancestor hops in the corrected work expression, including unchanged-parent numbering writes. Bound simultaneous space and prove query and output costs. Reconcile exact statements and run the source, axiom, and kernel checks. |

The old parent/level-only affected-set bound remains refuted. The
corrected bound counts actual visits with multiplicity, including
parent loops, candidate iterations, adjacency examinations and ancestor walks.

## Round 2 checkpoint

- `OrdinaryBFSQueue.scan_spec` and `OrdinaryBFSQueueInvariant.step_frontier`
  establish the row scan and FIFO frontier invariants for BFS:14, 18–20.
- `OrdinaryBFSInitialize.initialize_correct` proves that the FIFO program
  returns the complete joint state in round 1. It derives reachability,
  shortest levels, earliest parents, numbering, child lists, and level
  endpoints. It bounds the cursor by the input vertex count and counts
  one visit per supplied adjacency entry of each reached vertex.
- `OrdinaryBFSInsertionWindow.active_window` and `guard_defined` establish
  BFS:21 and BFS:revised:level_access through the first active interval.
  Its one-based endpoints span exactly the tail's level, include the tail,
  and initialize the write position. The case of an undiscovered head is
  included.
- The [round 2 receipt](evidence/r02-init/receipt.json) binds the initializer,
  insertion window, and round 1 deletion prescan to 171 source modules and
  96 checked ordinary-BFS statements on Lean `4.35.0-rc3`, with a fresh
  imported-kernel check.
- `OrdinaryBFSChildBlock.child_interval` proves the common initial block
  invariant for BFS:22 and BFS:28. Every position between two recorded
  children of a parent is also a child of that parent. The
  [child-block receipt](evidence/r02-child-block/receipt.json) adds this
  result to the earlier roots and checks 98 statements across 172 modules.
  Each repair loop still needs to maintain the block property while it
  overwrites the numbering.

### Layer-sweep lemmas

- BFS:22–23 and BFS:28–29. `OrdinaryBFSNumberingSweep.place_prefix`
  and `emit_prefix` prove that distinct emissions preserve the inverse
  invariant in the written prefix and leave the unwritten slots unchanged.
  `stale_or_after_last_write` equates the two index tests in the insertion
  candidate rule with membership outside the emitted prefix.
- BFS:22 and BFS:28. `OrdinaryBFSNumberingSweep.emit_aligned` equates an
  advance by the list length with all the omitted numbering writes when
  the block agrees in both maps at the current write pointer. The layer
  proof must derive this alignment from the actual fast-path condition
  on the transient state.
- BFS:23–24. `OrdinaryBFSInsertionQueues.choose_after_write` implements
  the equal-level candidate check on the live index maps and the current
  bucket. `monitor_enables_next` accounts for the present but empty bucket
  that forces processing of a monitored child. `offer_repeated` and
  `offer_preserves` give repeat suppression and preservation of exclusion
  marks. `OrdinaryBFSInsertionScan.scan_correct` threads those rules
  through a successor row, proves termination and counts every visit.
  Its lookup premises must follow from the current layer invariant.

The [sweep receipt](evidence/r02-sweep/receipt.json) records a fresh
imported-kernel replay and exact type and axiom checks for 117 statements
in the 175-module closure on Lean `4.35.0-rc3`.

### Parent loop

- BFS:21–22. `OrdinaryBFSParentEntry.enter_active` starts the combined tree,
  numbering, and scratch-queue invariant at the actual cursor returned by
  the corrected window. It uses the maintained relation between the linked
  tree's presence field and the old order. `first_child` verifies the head
  read on both child chains, including the separate real-root chain.
- BFS:23–24. `OrdinaryBFSChildEdit.edit_correct` reuses the verified indexed
  link edits and delayed level write. It charges at most 36 units in that
  tree-edit model. `OrdinaryBFSParentBody.emit_child` composes that edit
  with the numbering write and the successor scan. It derives the old
  parent rank lookups from the new tree state and proves that the current
  owner's pending bucket stays fixed. The successor scan counts the visits
  exactly for the child being emitted.
- BFS:22–24. `OrdinaryBFSParentLoop.run_parent` proves the composed
  fast and slow branches preserve the combined invariant. The proof
  consumes the linked child sequence through its cursor specification.
  Its remaining layer premises are distinct emissions and alignment when
  the guard chooses the fast branch. The slow branch counts every child
  visit and bounds its tree-edit units by the child count.

The [parent-loop receipt](evidence/r02-parent/receipt.json) checks 130
statements across 202 modules on Lean `4.35.0-rc3` with a fresh kernel
replay. [The server guard](check_server.py) checks the enforced systemd
memory, swap, and process limits before invoking the same verifier used
locally. Both entry points bind the replay to the pinned standard library.

### Live child cursor and initial dispatch

- BFS:22–24. `OrdinaryBFSLiveChildChain.walk_links` follows the next
  link in the current heap after each original child emission. Its proof
  uses disjointness from the pending bucket to frame the original child
  links, including the case that the child is monitored. Traversal reaches
  the sentinel after exactly one link read per original child and one
  closing read.
- BFS:22–24. `OrdinaryBFSLiveParent.live_correct` composes that traversal
  with the pending-bucket loop. The fast branch reads the physical head
  only when the size is positive and there is no pending bucket. It takes
  the same branch and returns the same state and counted visits as the
  parent-loop specification. Size accuracy, distinct emissions, and
  fast-branch alignment are its input premises.
- BFS:21–24. `OrdinaryBFSInitialParent.initially_distinct` derives the
  initial tail row's distinctness from the old BFS and the active guard.
  `run_tail_when_first` proves the actual first dispatch when the tail
  starts the parent layer. The live parent read returns the tail, the
  initial offer forces the slow branch, and the call emits the old child
  chain and the offered head.

The [live-cursor receipt](evidence/r02-live/receipt.json) binds the fresh
kernel replay and exact type and axiom checks for 142 statements across
205 modules to the local sources on Lean `4.35.0-rc3`.

### Initial sweep through the insertion tail

- BFS:22 and BFS:28. `OrdinaryBFSFastAlignment.before_first_child`
  characterizes the old prefix before a child block by level and parent
  rank. `retained_aligned` proves the head test suffices when the current
  row consists of the old unproduced children and the old prefix before
  the head has already been covered. The two prefixes have equal size,
  so the retained positions are consecutive and both maps already agree
  with every write that the fast branch skips.
- BFS:21–24. `OrdinaryBFSFirstDispatch.run_first_parent` derives
  distinctness and any required alignment at the first parent of every
  active insertion, for arbitrary tail positions.
- BFS:21–24. `OrdinaryBFSPreTailLoop.run_to_tail` forms and preserves the
  old-prefix condition over the actual inverse-numbering reads and live
  dispatches. All parents before the tail take the fast path, with at
  most one child-head link read per parent. Across this segment their
  tree, queues, and both numbering maps stay fixed.
- BFS:23–24. `OrdinaryBFSInitialTailRun.run_through_tail` reads the tail at
  its actual position and then executes its slow dispatch. The active
  guard places the offered head outside the prefix already produced and
  establishes that it is distinct from the old tail children. This covers
  every position of the tail in its layer and counts the old tail children
  plus one offer. The initial tree relation and accurate stored sizes
  remain representation premises.

The [initial-sweep receipt](evidence/r02-through-tail/receipt.json) binds
157 statements across 210 modules to exact types, axiom checks, and a
fresh kernel replay on Lean `4.35.0-rc3`.

### Semantic invariant at the tail exit

- BFS:21–24. `OrdinaryBFSFirstLayerMetric.first_distances` characterizes
  all shortest distances through the first affected level. A walk of
  length at most that level either exists in the old graph or ends at
  the insertion head at the affected distance. The active guard gives
  the tail's earliest-parent priority at the head, as proved by
  `OrdinaryBFSFirstLayerParents.first_parent_head`.
- BFS:23–24. `OrdinaryBFSPostTail.run_post_tail` composes those semantic
  facts with the executable tail dispatch. The old children get their
  numbering writes and the head gets the single logical parent and
  level edit. Only the head's row contributes adjacency visits. Its
  scan preserves the current bucket table. The emitted vertices have
  the asserted shortest levels and earliest parents in the old order.
- BFS:23–24. `OrdinaryBFSFirstLayerCut.post_tail_exact` characterizes the
  entire emitted prefix at that exit. It contains all vertices at
  shorter distances and exactly those at the first affected distance
  whose earliest parent in the retained parent order is at or before
  the tail. The physical entry relation supplies the original linked
  rows, level fields, and stored sizes.

The [tail-exit receipt](evidence/r02-post-tail/receipt.json) binds 177
statements across 216 modules to exact types, axiom checks, and a fresh
kernel replay on Lean `4.35.0-rc3`.

### Child rows and counts after the tail dispatch

- BFS:22–24. `VirtualOrderedReparent.reparent_rows` projects the actual
  indexed relocation to erasing the old occurrence and appending the head
  to the destination row. It accounts for the separate real-root list and
  temporary dummy attachments.
- BFS:22–24. `OrdinaryBFSPostTailRows.run_with_rows` connects those ordered
  rows to the live tail dispatch and proves the two child-count updates
  agree with the new row lengths. `old_owner` proves that an old owner is
  deeper or is later in the same layer. The equal-distance case removes the
  head from that later row before its dispatch.
- BFS:22–24. `OrdinaryBFSPostTail.run_post_tail_trace` gives the exact
  numbering writes, the prior read map, and a cursor beyond the parent
  layer. No vertex at the first affected distance acquires a monitor bit.

The [ordered-row receipt](evidence/r02-post-tail-rows/receipt.json) binds
191 ordinary BFS statements across 220 modules to exact source hashes,
statement types, axiom checks and fresh kernel replay on Lean `4.35.0-rc3`.

### Exit of the first affected layer

- BFS:22–24. `OrdinaryBFSAfterTailCut.plus_step` advances coverage with
  the head already emitted. `before_retained` and `later_aligned` justify
  the indexed fast guard even if the first old child was removed. The
  remaining row preserves sibling order.
- BFS:22–24. `OrdinaryBFSRemainingLayer.run_remaining` executes the
  remaining parent indices with the updated counts. It returns the exact
  concatenation of retained child rows. A fast dispatch charges no child
  visits. A slow dispatch writes numbering and scans only its linked row.
- BFS:21–24. `OrdinaryBFSFirstLayerExit.run_first_layer` runs from the
  active window to the endpoint. The emitted list has the retained old
  prefix, the tail's old children and head, and the later retained rows in
  parent order. It covers exactly the vertices within the affected
  distance with the matching levels and earliest predecessors in the
  preserved parent order. It visits only the head's adjacency, charges at
  most one child visit per emitted vertex of the affected distance, and
  bounds link reads by child visits plus twice the parent-layer width.

The [first-layer receipt](evidence/r02-first-layer-exit/receipt.json) binds
207 ordinary BFS statements across 224 modules to exact source hashes,
statement types, axiom checks and fresh kernel replay on Lean `4.35.0-rc3`.

### Candidates produced by the first sweep

- BFS:23–25. `OrdinaryBFSHeadOffer.offer_at_head` resolves the indexed
  equal-distance test against the prefix already written by the scan.
  `OrdinaryBFSHeadQueue.scan_described` proves the exact offer, monitor,
  and exclusion sets. Rotation can leave an empty active row when work
  consists of monitored children.
- BFS:23–25. `OrdinaryBFSNextFrontier.next_distance` characterizes the
  updated shortest-distance frontier one level beyond the head. An old
  vertex at that distance stays in the frontier if no shorter walk reaches it.
  Each new or shortened vertex in the frontier is adjacent to the head.
- BFS:23–25. `OrdinaryBFSHeadQueueExit.first_layer_head_queue` applies
  those facts to the actual first-layer result. Every queued or monitored
  vertex has the next shortest distance. The rotated row covers every
  newly reachable or shortened vertex of that distance. All old children
  of the head are monitored. For an equal-distance successor with a
  different owner, the comparison is expressed in the final emitted order.

The [head-queue receipt](evidence/r02-head-queue-exit/receipt.json) binds
226 ordinary BFS statements across 228 modules to exact source hashes,
statement types, axiom checks and fresh kernel replay on Lean `4.35.0-rc3`.

### Second sweep through the head

- BFS:23–25. `OrdinaryBFSSecondWindow.second_window` identifies exactly
  the vertices between the old lower endpoint and the newly emitted
  endpoint. Every slot reads a parent at the affected distance and has
  the matching forward index. `OrdinaryBFSSecondFrontier.build_rows`
  proves that the existing child rows and rotated offers cover the
  next shortest-distance frontier.
- BFS:23–25. `OrdinaryBFSSecondOrder.first_order` preserves relative order
  among retained vertices other than the head. When the head stays at
  its old distance, any vertex preceding it in the updated order also
  preceded it originally. These facts justify skipping an aligned
  live row before the head.
- BFS:23–25. `OrdinaryBFSSecondBeforeHead.run_prefix` executes the indexed
  prefix and emits the retained rows with zero adjacency visits and tree
  edits. `OrdinaryBFSSecondHead.run_through_head` reaches the actual head
  by an indexed read and joins its dispatch into the sweep. The
  equal-distance tie prevents its offers from duplicating any already
  emitted child. Throughout this segment, link reads are at most child
  visits plus twice the number of processed parents, and tree charges
  are at most 36 per child visit.

The [second-sweep prefix receipt](evidence/r02-second-head/receipt.json)
binds 246 ordinary BFS statements across 233 modules to exact source
hashes, statement types, axiom checks and fresh kernel replay on
Lean `4.35.0-rc3`. It includes the extended head-queue statement with
the actual window, endpoint and emitted-order witnesses. The older
head-queue receipt remains bound to its original source at `42b4ecda00`.

### Live child counts and retained rows after the head

- BFS:22–25. `OrdinaryBFSRowCounts.counts_moved` proves that a
  relocation maintains each stored child count through at most two
  keyed writes. The real root row uses the same count interface. The
  proof derives the result from the represented, duplicate-free
  linked rows and the exact logical parent frame.
- BFS:23–25. `OrdinaryBFSCountedParent.counted_parent` reads the count of
  the current owner and updates the index inside the actual pending
  traversal. The linked-row and fast branches keep the counters.
  The counted result projects to the existing live dispatcher, with
  one size lookup per parent and at most nine selected counter units
  per pending child. Those units count logical parent reads, the
  equality test, and the keyed counter reads, arithmetic and writes.
- BFS:23–25. `OrdinaryBFSCountedSecond.counted_second_head` reads the
  head's rank from the maintained numbering, runs the checked prefix,
  and threads the head's updated size index into the remaining range.
  If another parent is scheduled, its indexed lookup and current
  linked-row size are derived from the returned state. The retained
  rows of the other owners are their pre-head rows filtered by current
  parenthood in the original row order. Parents outside the head's
  pending bucket are preserved. `finish_at_head` closes the executable
  sweep when the head occupies its final parent slot.

The [counted-sweep receipt](evidence/r02-counted-second/receipt.json)
binds 269 statements across 238 modules to exact source hashes,
statement types, allowed axioms and fresh imported-kernel replay on
Lean `4.35.0-rc3`. It includes the new approach witnesses in
`OrdinaryBFSSecondHead`. The earlier second-sweep prefix receipt
remains bound to its original source at `550f877901`.

### Complete counted second sweep

- BFS:23–25. `OrdinaryBFSScanLocality.scan_local` proves locality of the
  actual scan, including preservation of other parent buckets and
  previously excluded monitor bits. `OrdinaryBFSHeadEffects.head_live`
  derives the head's assignments and exact adjacency visits from
  the monitored and promoted branches.
- BFS:23–25. `OrdinaryBFSAfterHeadLoop.tail_range` checks every remaining
  parent. Each retained row excludes the actual head offers, is
  disjoint from the emitted prefix, and satisfies the fast-branch
  alignment test whenever that branch is taken. These remaining
  dispatches leave both the tree and queues unchanged.
- BFS:23–25. `OrdinaryBFSSecondComplete.counted_second_complete` is about
  the return of the executable counted sweep on an active insertion.
  The new endpoint agrees with the numbered output. Its added layer
  contains exactly the vertices at the next updated shortest distance,
  with their earliest predecessors in the completed parent order.
  The theorem records exact adjacency visits and bounds on link reads,
  tree charges, and the selected size-index operations.

The [complete second-sweep receipt](evidence/r02-second-complete/receipt.json)
binds 294 statements across 243 modules to exact source hashes, statement
types, allowed axioms, and fresh imported-kernel replay on Lean
`4.35.0-rc3`. It includes the extended head and counted head statements.
The earlier counted-head receipt remains bound to `f14f9e6bc6`.

### Work queued by the second sweep

- BFS:23–25. `OrdinaryBFSNextScanLog.studied_scan_log` derives an ordered,
  duplicate-free record of new targets from the actual indexed child writes
  and successor scans. Every recorded target is at the next shortest
  distance. A scanned old owner marks its children, so an equal-distance
  target cannot first be scheduled by a different scanner after its old
  owner has been written.
- BFS:23–25. `OrdinaryBFSThirdFrontier.second_rotated_frontier` relates the
  returned queues of the counted second sweep to that record. It proves
  the exact FIFO rows, empty and active buckets, and monitor and exclusion
  bits after rotation. Every newly reachable or shortened vertex at the
  following distance is scheduled by its earliest predecessor in the full
  emitted layer. Each scheduled equal-distance target either keeps its
  old owner or is offered by a scanner earlier than that owner.

The [rotation receipt](evidence/r02-third-frontier/receipt.json) binds 325
statements across 250 modules to exact source hashes, statement types,
allowed axioms, and fresh imported-kernel replay on Lean `4.35.0-rc3`.
The complete second-sweep receipt remains bound to the sources at
`6cfa83f549`. The rotation receipt remains bound to `932ee7fce7`.

### Successor scans at an arbitrary later layer

- BFS:23–25. After the head's layer, incoming edges to a vertex at the next
  shortest distance already existed before the insertion. If that vertex is
  newly reachable or shortened, every predecessor in the current layer is
  also newly reachable or shortened, and at least one such predecessor
  exists. At equal distance the original parent still lies in the current
  layer. These facts are stated in `OrdinaryBFSLayerPredecessors`.
- BFS:23–25. `OrdinaryBFSNextScanLog.studied_scan_log` now takes an arbitrary
  scan depth and current owner. The exclusion invariant for already reached
  shorter distances gives the next-distance proof. The returned record
  includes both directions of the tie rule. An accepted equal-distance
  hit keeps its old owner or precedes it, and every equal-distance neighbor
  of a scanner that owns it or precedes its owner is recorded by that scan,
  unless its exclusion bit was already set when the trace began.
- BFS:23–25. `OrdinaryBFSThirdFrontier.second_rotated_frontier` derives that
  invariant for the actual counted second sweep. Its equal-distance
  coverage is measured in the full emitted layer order, and it proves
  that a vertex covered at the following distance cannot already carry
  an initial exclusion bit.

The [arbitrary-layer scan receipt](evidence/r02-layer-scan/receipt.json)
checks 333 statements across 251 modules on Lean `4.35.0-rc3`, with exact
source hashes, statement types, allowed axioms, and fresh imported-kernel
replay. It remains bound to `b77d36e9a8`.

### Earliest parents in the rotated third frontier

- BFS:23–25. `OrdinaryBFSQuietOrder.quiet_order` uses the original child
  lists and the emitted owner order to compare each unscanned vertex
  with original vertices at its level. For quiet rows on either side of
  the insertion head, the original child order is preserved. A quiet
  row before a scanned original vertex also precedes that vertex's old
  row.
- BFS:23–25. `OrdinaryBFSFrontierPriority.actual_third_frontier_priority`
  compares every updated predecessor at distance `target+1` for each
  vertex at distance `target+2`. The actual second sweep schedules every
  recorded vertex under its earliest predecessor. Every unrecorded
  vertex keeps its old earliest predecessor. Before the third sweep,
  all such vertices keep their original parent and level fields. The
  queues either offer a promotion under the earliest predecessor,
  activate that predecessor for a monitored child, or leave an
  unchanged child with neither an offer nor a monitor bit.

The [third-frontier priority receipt](evidence/r02-frontier-priority/receipt.json)
checks 343 statements across 253 modules on Lean `4.35.0-rc3`, with exact
source hashes, statement types, allowed axioms, and fresh imported-kernel
replay. It remains bound to `3929e67aa6`.

### Third-sweep inputs and mixed child rows

- BFS:23–25. The rotated queues give disjoint promotion and monitor
  guards. An offer with a different old parent has its monitor bit
  clear. A monitored child has no offer at any owner. A retained child
  already has the correct stored level. The proof uses first-hit
  uniqueness and the initial exclusion invariant.
- BFS:23–25. `OrdinaryBFSDispatchEntry.actual_third_dispatch_entry`
  checks the actual returned second-sweep state after rotation. It
  provides the owner reads, next write index, maintained row sizes and
  executable child guards for every vertex at the next shortest
  distance under its earliest predecessor.
- BFS:23–25. `OrdinaryBFSMixedParent.counted_mixed_parent` checks the
  existing counted dispatch on a live row with the required alignment,
  disjointness and child guards. The fast branch advances a quiet
  block. The slow branch processes the linked row and then the pending
  bucket. Both establish the written parent and level fields. The
  exact adjacency charge is the sum of successor lengths of the
  children that actually scan. The write traces concatenate across
  owners, and their scan sequence is a sublist of the written sequence.

The [mixed-dispatch receipt](evidence/r02-mixed-dispatch/receipt.json)
checks 353 statements across 256 modules on Lean `4.35.0-rc3`, with
exact source hashes, statement types, allowed axioms, and fresh
imported-kernel replay. It remains bound to `b56189de5e`.

### Complete counted third sweep

- BFS:23–25. `OrdinaryBFSThirdRows.retained_after_second` derives the
  actual third-sweep linked rows from the second-sweep endpoint. Each
  row is the original child list filtered by the already written
  vertices. `OrdinaryBFSLiveSweepRows.owner_entries` proves that a live
  row and its pending bucket contain exactly the next-distance vertices
  assigned to the current owner. It derives the dispatcher’s
  disjointness and guard premises.
- BFS:23–25. `OrdinaryBFSLiveSweepAlign.sweep_fast_alignment` derives
  fast-path alignment at every live cut. At a quiet owner, the
  original vertices before the first retained child are already
  written. The first-child cursor test then certifies the whole
  block.
- BFS:23–25. `OrdinaryBFSLiveSweepStep.advance_owner` checks one actual
  counted dispatch and preserves the invariant. It filters the
  remaining linked rows, preserving their order, and keeps the
  pending keys and protected monitor bits for later owners.
- BFS:23–25. `OrdinaryBFSLiveSweepRun.actual_counted_third` executes the
  counted range on the actual rotated second-sweep state. Its written
  list contains exactly the next shortest-distance layer. Every
  stored label names the earliest predecessor, the row sizes remain
  correct, and the actual adjacency visit count is the sum of the
  scanned successor lengths. The range theorem applies at any
  positive depth when supplied with the corresponding sweep-entry
  and live-cut invariants.

The [complete third-sweep receipt](evidence/r02-live-sweep/receipt.json)
checks 368 statements across 261 modules on Lean `4.35.0-rc3`, with
exact source hashes, statement types, allowed axioms, and fresh
imported-kernel replay.

### Induction step for repeated counted sweeps

- BFS:23–25. `OrdinaryBFSNextScanLog.studied_mixed_log` extracts the
  ordered offers across owner changes and quiet blocks from the actual
  write trace. `OrdinaryBFSMixedRotation.record_sweep_exit` gives the
  exact buckets, monitor and exclusion marks after rotation. The log
  records hits only at actual scans and measures tie priority in the
  full emitted order.
- BFS:23–25. `OrdinaryBFSLiveSweepOrder.quiet_compare` and
  `quiet_row` prove the required comparison with original
  same-depth vertices both within and between emitted child blocks.
  `OrdinaryBFSMixedPriority.prioritize_rotation` uses this comparison
  and the mixed log to compare an offer with every eligible parent,
  including quiet parents. Each vertex in the following layer is
  promoted, monitored, or retained at its earliest predecessor.
- BFS:23–25. `OrdinaryBFSThirdRows.retained_after_second` and
  `OrdinaryBFSLiveSweepStep.advance_owner` establish and preserve the
  actual linked rows of all reachable future owners.
  `OrdinaryBFSRepeatSweep.actual_third_configuration` establishes the
  entry invariant from the first two counted routines.
  `OrdinaryBFSRepeatSweep.advance_sweep` derives the same invariant for
  the successor depth from the actual counted-range return and queue
  rotation. It identifies the stored earliest parent and level of each
  emitted vertex and the exact adjacency visits for that range.

The [repeated-sweep receipt](evidence/r02-repeat-sweep/receipt.json)
checks 381 statements across 265 modules on Lean `4.35.0-rc3`, including
exact source hashes, statement types, axiom checks, and fresh imported-kernel
replay.

### Stopping and termination of the repeated insertion phase

- BFS:25. `OrdinaryBFSInsertionCardinality.forward_keys` identifies the
  forward dictionary domain as the old keys together with newly emitted
  vertices. `reverse_slots` checks the dense positive reverse slots.
  The two cardinalities are maintained by the indexed writes.
  `OrdinaryBFSInsertionQueues.Marked.laterExact` checks the occupancy
  flag against the actual next table, including occupied empty monitor
  buckets.
- BFS:25 and BFS:revised:level_access.
  `OrdinaryBFSInsertionBounds.finish_on_prefix` binds the saved
  next start, next end, and level-end write to the real write cursor.
  `trim_sizes` and `trim_reads` give the bounds and retained entries
  of both truncation operations.
- BFS:25. `OrdinaryBFSInsertionStop.stop_on_layer` proves that either
  stop branch has written all reachable vertices and any continuing
  branch has emitted a nonempty layer.
  `OrdinaryBFSInsertionSuffix.suffix_stops` proves termination of the
  executable repeated phase from its numeric entry invariant, with
  bound `|V| - |writtenPrefix| + 1`. The returned prefix has exactly
  the reachable vertices. The returned numbering and row counts
  satisfy their invariants.

The [repeated-phase stopping receipt](evidence/r02-insertion-suffix/receipt.json)
checks 400 statements across 269 modules on Lean `4.35.0-rc3`, with
exact source, type and axiom hashes and fresh imported-kernel replay.

### Guarded insertion through the last sweep

- BFS:21 and BFS:25. `OrdinaryBFSInsertionFirstExit.first_exit_exact`
  applies the appendix's outer test to the initialized window and to
  the actual first-sweep return. The selected-neighbor description
  supplies the idle-queue premise even when a monitored child leaves
  an occupied empty bucket. A first-sweep return contains all reachable
  vertices. Continuation establishes the written level endpoint.
- BFS:25 and BFS:revised:level_access.
  `OrdinaryBFSInsertionSecondExit.second_exit_exact` checks the
  second-sweep stop and derives the numeric entry of the repeated
  phase from the actual cursor and level-end writes on continuation.
- BFS:21–25. `OrdinaryBFSInsertionEntry.insert_terminates` checks the
  unchanged guard and all three routes to a successful active return.
  The active return's prefix is exactly the reachable vertex set.
  The raw tree satisfies its representation invariant and its row
  counts agree with the linked rows.
- BFS:25. `OrdinaryBFSInsertionFinishNumbering.returned_numbering`
  closes both dictionaries over the returned order.
  `returned_tree_domain` identifies the live tree domain with
  reachability and shows that unreachable vertices have neither a
  logical parent nor a stored level.

The [guarded insertion receipt](evidence/r02-insertion-entry/receipt.json)
checks 411 statements across 273 modules on Lean `4.35.0-rc3`,
including source hashes, statement types, axiom checks, and a fresh
imported-kernel replay.

### Stored shortest levels and earliest predecessors

- BFS:18–25. `OrdinaryBFSInsertionFirstLabels.first_labels` uses the
  unchanged lower window to turn earliest-parent comparisons in the old
  order into comparisons in the actual first-sweep output. It derives
  the root at the head, shortest stored levels, and level order.
- BFS:23–25. `OrdinaryBFSInsertionLabels.append_labels` extends those
  semantics across a written layer. The second-sweep head effects and
  the later sweeps' actual write traces preserve the earlier fields.
  `OrdinaryBFSInsertionEntry.insert_terminates` returns this label
  invariant at either early exit or after the repeated phase.
- BFS:18–25. `OrdinaryBFSInsertionFinishLabels.returned_shortest_parents`
  identifies the stored parent function with `ParentState.first` in
  the actual returned order. Stored levels are shortest and
  nondecreasing. Each stored parent edge increases the level by one.
- BFS:23–25. `OrdinaryBFSInsertionSecondOrder.second_parent_order`
  checks the parent ranks of the real second-sweep blocks.
  `OrdinaryBFSLiveSweepRun.run_live_sweep` checks the same ordering
  across actual counted dispatches. `three_point_of_parent_order`
  derives the three-point property from a global parent-rank order.

The [insertion labels receipt](evidence/r02-insertion-labels/receipt.json)
checks 424 statements across 277 modules on Lean `4.35.0-rc3`,
including exact source hashes, statement types, axiom checks, and a fresh
imported-kernel replay.

### Returned BFS order and nonempty sweeps

- S05.insertion and BFS:23–25. `OrdinaryBFSInsertionFirstOrder.first_parent_order`
  proves parent-rank order for the original child blocks and the inserted
  head. It uses the pre-tail coverage of the actual leading dispatch.
  `OrdinaryBFSInsertionLayerOrder.append_parent_order` carries this order
  across layers. A shortest predecessor of any earlier non-root vertex
  lies before the current owner layer.
- S05.insertion. `OrdinaryBFSInsertionFinishLabels.returned_bfs_order`
  obtains the three-point property for the actual returned order.
  `returned_valid_view` combines it with exact reachability, shortest
  levels, and the tight stored parent edges.
- BFS:25 and BFS:revised:level_access. Each occupied pending bucket has a
  successful hit at the next depth in the actual scan trace, including
  monitor-only buckets. `OrdinaryBFSInsertionNextDepth.continuing_has_next`
  uses these witnesses and the exact dictionary sizes to show that
  continuing always reaches a nonempty layer. The guarded return's final
  sweep interval is nonempty on all active paths.

The [insertion order receipt](evidence/r02-insertion-order/receipt.json)
checks 433 statements across 280 modules on Lean `4.35.0-rc3`,
including exact source hashes, statement types, axiom checks, and a fresh
imported-kernel replay.

### Exact level-end arrays

- BFS:25 and BFS:revised:level_access. `OrdinaryBFSInsertionFirstEnds.first_prefix_ends`
  identifies every reused boundary below the first affected depth from
  the unchanged lower window of the actual first sweep.
- BFS:25. `OrdinaryBFSInsertionLevelArray.finish_written_layer` relates the
  physical level-end write and truncation to the exact label counts. It
  retains all earlier boundaries, records the new prefix length, and
  excludes later entries at a terminal return. The first, second, and
  repeated sweep proofs each establish its premises from their actual
  nonempty emitted layer.
- S05.insertion. `OrdinaryBFSInsertionFinishNumbering.returned_level_ends`
  proves that the active insertion result contains the exact endpoint at
  every index, that the array length is the returned depth plus one, and
  that the last entry equals the returned order length.

The [insertion level-end receipt](evidence/r02-insertion-level-ends/receipt.json)
checks 440 statements across 282 modules on Lean `4.35.0-rc3`,
including exact source hashes, statement types, axiom checks, and a fresh
imported-kernel replay.

### Guarded insertion and its complete joint state

- BFS:22–24. `OrdinaryBFSInsertionOwnerRows.live_owner_row` checks
  that the physical parent dispatch retains the linked row and appends
  promoted children in emitted order. `rows_after_dispatch` preserves
  completed rows and makes the executing owner's row exact for the
  enlarged written order.
- BFS:23–25. `OrdinaryBFSInsertionFirstRows.first_processed_rows`
  verifies all completed first-sweep rows, including the old tail's
  enlarged block. `OrdinaryBFSInsertionSecondRows.second_processed_rows`
  uses the actual counted head dispatch and the retained blocks before
  and after it to cover every owner in the first written layer. `suffix_stops`
  propagates these rows through every later counted sweep.
- BFS:25. `OrdinaryBFSInsertionResultState.returned_rows` establishes
  all terminal rows. The exact tree domain and tight parent levels force
  empty rows outside the reachable tree and at the final depth.
- S05.insertion. `OrdinaryBFSInsertionResultState.insert_preserves_joint_state`
  proves that the actual guarded insertion terminates and preserves the
  full corrected state. Active returns provide `OrdinaryBFSState.Valid`,
  the ordered linked representation, exact stored row counts, the actual
  forward and reverse numbering, and the stored level ends. The inert
  branch keeps the original representation and proves it valid for the
  updated graph.

The [guarded insertion receipt](evidence/r02-insertion-joint/receipt.json)
checks 453 statements across 286 modules on Lean `4.35.0-rc3`,
including exact source hashes, statement types, axiom checks, and a fresh
imported-kernel replay.

### Linked subtree prescan after tree-edge deletion

- BFS:27. The executing prescan reads stored child pointers with the recorded
  row sizes. It processes one layer at a time and terminates within the old
  order length. Every visited vertex is in the old subtree, every subtree
  vertex is visited, and every visit carries its old parent.
- BFS:27-28. The actual candidate table contains exactly the admitted updated
  predecessors of subtree vertices. Each surviving subtree vertex has a
  path from an outside candidate through the subtree. The ancestor test
  follows real parent pointers and counts each pointer read.
- BFS:27-29. Every monitored subtree vertex is reachable in the updated
  graph. Every subtree vertex absent from the reverse cleanup log is
  reachable as well. The log contains exactly the flagged vertices.

The [deletion prescan receipt](evidence/r03-deletion-prescan/receipt.json)
checks 493 statements across 291 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Guarded deletion and its first indexed repair window

- BFS:26-27. The inert guard preserves the original valid state. The active
  guard completes the linked prescan, reads the indexed window, and cuts
  exactly the old tree edge while retaining the old vertex domain.
- BFS:27. The prescan visits each subtree vertex once. Its monitor and
  cleanup flags are disjoint and cover the whole subtree.
- BFS:28. Each owner emits the actual linked row first, then candidates
  that have neither been carried nor excluded. Its two blocks are
  disjoint. The first window preserves unread owner slots, the linked
  tree model, and exact stored row sizes. The output numbers are the
  actual writes, and exclusion records exactly the affected emissions.

The [first repair-window receipt](evidence/r03-deletion-first-window/receipt.json)
checks 534 statements across 299 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Exact first repaired shortest layer

- BFS:28. The first indexed window reads exactly the preceding distance
  layer. Its owners have distinct indices. Their carried children and
  candidates extend the retained prefix without a duplicate.
- BFS:28. The actual emitted vertices are exactly those at the next
  shortest distance in the updated graph. The retained prefix and the
  emissions form the exact set through that depth. Both numbering
  directions represent this prefix.
- BFS:28. Each emitted vertex has its earliest surviving predecessor
  in the retained prefix as its actual stored parent. The first-hit
  proof accounts for both the carried child and the candidate arms.

The [first repaired-layer receipt](evidence/r03-deletion-first-layer/receipt.json)
checks 561 statements across 307 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Stored state and control after the first deletion sweep

- BFS:28. The first sweep stores the exact level on each emitted vertex
  and preserves every other stored level. The physical linked row of
  each completed owner is the corresponding ordered part of the prefix.
- BFS:28-29. The actual stop test writes the completed owner endpoint
  and truncates on exit. An empty emitted layer or exhausting the inverse
  index implies complete updated reachability. A continuation reads
  exactly the newly written vertices with their stored levels, preserves
  the index capacity, and strictly decreases the remaining-slot measure.
- BFS:28. The metric, parent and exclusion conditions of
  `OrdinaryBFSDeletionLayerCoverage.LayerFacts` suffice to establish the
  exact emitted shortest layer of an executing later window.

The [first joint-state receipt](evidence/r03-deletion-first-state/receipt.json)
checks 592 statements across 317 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Exact second layer and order across repair windows

- BFS:28. The actual first continuation enters the exact next owner
  interval with the verified metric prefix and both stored numbering
  directions. The second executable sweep yields precisely the next
  shortest layer, with its stored level writes and completed linked rows.
- BFS:28. An executing window chooses the earliest updated predecessor
  for every emitted vertex. For an affected vertex the prescan supplies
  every eligible competing predecessor. For an unaffected vertex its
  retained parent precedes any later competitor by the prefix order
  invariant. The theorem applies to the stored parents and uses the
  candidate predicate of the actual linked prescan.
- BFS:28. The expanded prefix preserves the old relative order of each
  unaffected vertex against the vertices now preceding it. In a shared
  owner block the retained children keep their old order and precede all
  appended candidates. Rows of owners outside the window remain sublists
  of their input rows. The actual cut and first repair supply these facts
  for the first sweep without an order assumption on its output.

The [window-order receipt](evidence/r03-deletion-later-order/receipt.json)
checks 605 statements across 324 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Total execution of the tree-edge deletion repair loop

- BFS:28. The actual cut initializes the invariant from the old valid
  certificate. Every `step` executes its owner window with the linked
  prescan's candidates, preserves stored shortest levels and earliest
  parents for the written prefix, and maintains both numbering maps.
- BFS:28. Completed rows remain the ordered child blocks of the written
  prefix. Rows of later owners remain sublists of the old rows. The
  numbered prefix is nondecreasing by shortest distance and preserves the
  stated relative-order invariant for unaffected vertices.
- BFS:28–29. A continuation strictly decreases the number of remaining
  slots. From the actual tree-edge deletion entry, running with that
  budget plus one returns a terminal prefix containing exactly the
  reachable vertices. The theorem specifies the terminal flag and
  numbering state before the final boundary append and reverse cleanup.

The [repair-loop receipt](evidence/r03-deletion-total-loop/receipt.json)
checks 618 statements across 331 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Complete executable deletion and returned certificate

- BFS:26–28. The actual unchanged branch preserves the linked
  certificate. In the tree-edge branch, each emitted block is ordered
  by the actual owner slot. The global parent ranks and exact depth
  order yield the three-point characterization on the repaired order.
- BFS:28–29. The loop writes the exact completed endpoints. The final
  append uses the last endpoint and the stored write cursor and gives
  the canonical level array. The old array representation is an input
  invariant at every index.
- BFS:29. Precisely the newly unreachable vertices remain marked in the
  actual reverse log. They are visited as leaves, with children before
  their old parents. Every leaf erasure updates linked incidence, cached
  counts, its forward index, and the next stale inverse slot. Reachable
  parents, levels and completed child rows survive.
- S06.deletion. `OrdinaryBFSDeletionUpdate.delete_correct` composes both
  guards, the linked prescan, the cut, the terminating layered sweep,
  endpoint sealing and reverse cleanup. The result has the complete
  `Valid` and `Linked` certificate, exact cached counts, and exact
  inverse numbering at every positive slot.

The [complete deletion receipt](evidence/r03-deletion-final/receipt.json)
checks 640 statements across 363 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay. The earlier repair-loop receipt remains bound to `7b10dd8c65`.

### Initialized finite mixed histories

- BFS:14,18–20. The executable FIFO initializer supplies the reached
  order, parent and level fields. A pass in discovery order materializes
  the linked tree and cached row sizes. Each fresh vertex is appended to
  its already allocated parent's real child row. The initial boundary
  array has the exact value at every slot and at most one slot per
  reached vertex.
- S06.histories. `OrdinaryBFSFiniteHistory.finite_history_total` starts
  from the graph initializer and composes the original executable
  insertion and deletion calls for any finite mixed history. Its trace
  carries a valid logical and linked certificate at every step. The
  input uses a fixed vertex set, update endpoints in that set, and
  adjacency rows for the corresponding updated graph. Closedness is
  inherited by each update, so all reached vertices fit the insertion
  fuel budget.

The [initialized-history receipt](evidence/r03-initialized-histories/receipt.json)
checks 657 statements across 370 modules on Lean `4.35.0-rc3` with exact
source hashes, statement types, allowed axioms, and a fresh imported-kernel
replay.

### Retained state in both update paths

- `OrdinaryBFSNumberingFrame.place_frame` protects inverse slots before the
  write cursor, and `advance_frame` proves that the aligned-row skip preserves
  those slots as it advances the cursor.
- `OrdinaryBFSInsertionNumberingFrame.inserted_prefix_frame` applies this
  frame through both specialized sweeps and every executed repetition. At
  the returned certificate, the old forward and inverse positions agree
  through the initial cut. Endpoints through the tail's level also agree.
- `OrdinaryBFSDeletionLocality.delete_tree_frame` applies the deletion
  window, repair, and cleanup results to the executed tree-edge branch. It
  preserves both numbering directions through the last owner of the cut and
  level endpoints before the cut's owner level. Every previously reached
  vertex outside the old deleted-edge subtree stays reached with its old
  parent and level, and the established outside-order relation persists.

`BFS:37` still needs an explicit frame for the state accessed by the two
updates, including the owner loops, adjacency scans, ancestor walks, and
cleanup. The retained-value results above cover the named certificate
fields. Round 4 uses the same executions to count visits and pointer walks,
charge indexed and dictionary operations, and bound simultaneous space.

### Indexed candidate rows for deletion accounting

- `OrdinaryBFSIndexedCandidateRows.add_correct_cost` proves that a pair
  membership lookup and a linked append implement the original ordered
  candidate insertion. They use one modeled dictionary or link operation
  for a duplicate and nine for a new pair. `read_correct_cost` returns the
  exact row with one size lookup and one link read per entry plus the final
  sentinel read.
- `OrdinaryBFSIndexedIncoming.incoming_refines` proves that this table
  preserves the original ordered candidates and monitor results across a
  predecessor row. The counter charges each examined entry and actual
  parent-pointer reads. The bound is `18 * examined + 3 * ancestorReads`
  in the unit-dictionary model, with the old traversal bound supplied
  by the caller.

The [retained-state and indexed-row receipt](evidence/r03-retained-state-indexed-incoming/receipt.json)
checks 693 statements across 376 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms, and a fresh
imported-kernel replay.

### Indexed deletion in the unit-dictionary word RAM

The same-execution refinement supports BFS:26–30, BFS:37 and
BFS:revised:accounting. It uses the valid linked input, exact updated
predecessor rows and the cached old numbering size. It inherits the
original deletion termination measure and returned certificate.

- `OrdinaryBFSIndexedPrescan.tree_prescan_touches` identifies the
  examined predecessor rows by old-subtree membership. Its indexed
  prescan returns the original monitor state and reverse log and builds
  the represented candidate table in the original order.
- `OrdinaryBFSIndexedDeletion.delete_indexed_correct` passes that table to
  every executed repair window and runs the boundary and cleanup steps
  on the result. Its returned certificate equals that of the verified
  deletion, with the same unchanged and tree-edge branches.
- `OrdinaryBFSIndexedDispatch.window_work` counts one owner per executed
  slot. Across the full repair the linked child and candidate rows charge
  one read per row entry and four fixed reads per owner, including both
  row sizes and both sentinels.
- `OrdinaryBFSBoundaryEdits.finish_edits` charges a boundary write or append
  per repair layer and one removal per truncated tail entry. The terminal
  seal appends at most one entry. `delete_indexed_tree` also bounds cleanup
  by 47 units per reverse-log entry, with log length at most the number
  of visited prescan vertices.

The [indexed deletion receipt](evidence/r04-indexed-deletion/receipt.json)
checks 725 statements across 383 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms, and a fresh
imported-kernel replay.

### Same-execution deletion operation bound

The deletion branch of `S07.cost` uses the unit-dictionary word RAM
from BFS:revised:accounting. The inputs are the linked certificate,
cached positions and sizes, stored level boundaries, and the exact
post-edit predecessor rows. The meter reads its initial window from
the endpoint array and starts the sweep from the stored numbering.

- `OrdinaryBFSMeteredPrescan.scan_from_walk` accounts for both linked
  child-row traversal and construction of the next layer. Each
  generated pair is visited in the remainder of the same prescan.
  The adjacency counter is exactly the sum of the examined
  predecessor-row lengths.
- `OrdinaryBFSMeteredRepair.repair_meter_refines` uses the checked
  child and candidate arms on the indexed rows. It charges the
  numbered-owner iteration, calls on every row entry, the copies of
  emitted lists, and the actual write, append, and pop counts of the
  boundary array.
- `OrdinaryBFSDeletionCost.delete_full_work` proves that the metered
  deletion terminates and returns the same certified state as the
  verified appendix. Both the unchanged and tree-edge cases satisfy
  the bound `128 * (1 + P + C + Q + X + L + B + H)` for the returned
  operation counters. Here the prescan contributes its per-pair work
  to `C`, and `H` counts parent-pointer reads. Fixed scalar costs
  inside ancestry tests are charged to `X` and `H`. Using the paper's
  full parent-visit count and total ancestor work can only increase
  the right-hand side.

The [same-execution deletion cost receipt](evidence/r04-deletion-cost/receipt.json)
checks 743 statements across 389 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms, and a fresh
imported-kernel replay.

### Indexed insertion sweeps in the unit-dictionary word RAM

The stored fast guard, live child chain and pending bucket return the original
parent state. The indexed range charges `81C + 48X + 51P + 1`, where `C` counts
child emissions, `X` counts inspected adjacency entries and `P` counts dispatched
parents. A fast skip contributes to `P` and emits no children.

- `first_refines` starts from the cached numbering and level-end array, sweeps
  to the inserted edge's tail, and returns the same first-layer exit and sizes.
- `second_refines` starts after rotation, checks both ranges through the head, and
  threads the updated counts through the rest of the layer.
- `finish_refines` performs indexed endpoint writes or appends and one pop per
  dropped tail entry. `suffix_refines` follows the verified branch decisions to
  the same final state and stop with cost `81C + 48X + 51P + 37L + B` for
  `L` executed layers and `B` actual endpoint edits. This includes queue role swaps.

The [insertion sweep receipt](evidence/r04-insertion-sweeps/receipt.json)
checks 777 statements across 400 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Same-execution ordinary insertion operation bound

`OrdinaryBFSInsertionCost.insert_full_work` proves that the stored guard, both initial
layers, later sweeps and scratch release terminate with the same verified certificate.
The unchanged branch uses 16 units. The active branch costs at most
`4096 * (1 + P + C + X + L + B)` in the unit-dictionary word RAM. `C` includes
ordinary children and queued candidates, as in the corrected manuscript.

Each queue write records its actual key in a bounded journal. Rotation clears the
old row store by following its journal and the exit clears both row stores and
both flag maps. `rotate_journal` preserves the sum of retired and live weighted
entries. The successor and sweep proofs charge increments to the same call.
`journal_on_universe` bounds this sum by nine times the size of a finite
vertex universe because the exclusion log admits each vertex at most once.

The [complete insertion receipt](evidence/r04-insertion-cost/receipt.json)
checks 809 statements across 404 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.
The earlier sweep receipt refers to the source snapshot at `27c908b194`.

### Path queries and manuscript witnesses

- **BFS:17.** `sparse_quadratic_witness` proves that a graph with `2k+1` vertices and `2k`
  arcs needs `k(k+2)` entries across its separately stored source-rooted numberings.
  The source SCCs are singletons. `virtual_root_has_different_domain` shows how adding
  a root can change the domain of a source query.
- **BFS:34.** `finite_history_queries` supplies queries at every cut of the same checked
  mixed execution. Reachability costs two units. A reachable query emits a simple
  shortest path for six units per output vertex plus four.
- **BFS:35.** `figures_replay` checks the initializer, insertion `(1,7)` and deletion
  `(1,3)` against the three displayed orders, parents, levels and cached indices.
  The insertion shortens paths to 7 and 8 and preserves their displayed indices.
- **BFS:14.** `pending_buffer` bounds one returned pending-row list together with the
  weighted insertion journal by ten records per vertex. This is a component of the
  simultaneous storage proof.

The [query and witness receipt](evidence/r04-query-witnesses/receipt.json)
checks 845 statements across 409 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Linked certificate storage

- **BFS:14.** `initialized_storage` proves that the actual initializer returns a valid
  certificate whose two link heaps fit in `4n` addresses and whose order and boundary
  arrays together have at most `2n` entries. Here `n` is the length of the exhaustive
  vertex enumeration. A link address may hold both a next and a previous pointer.
- Node insertion and removal, edge insertion and removal, and reparenting preserve
  the support invariant. During the append-before-remove detachment, the two heaps
  fit in `4n+1` addresses, including the temporary second occurrence.
- `pending_indexed_supported` carries the invariant through a complete pending row
  of the indexed insertion. The remaining insertion and deletion paths still need
  composition, and the simultaneous bound must include adjacency and update scratch.

The [link storage receipt](evidence/r04-link-space/receipt.json)
checks 880 statements across 414 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Storage through the first insertion sweep and deletion cleanup

- **BFS:14.** `parent_indexed_supported` covers the indexed parent skip, ordinary-child
  cursor and pending row in both counting modes. `first_indexed_supported` carries
  the invariant from the input tree through the complete first insertion sweep.
- `cleanup_supported` preserves the invariant along the actual reverse deletion log.
  The deletion prescan and repair loop still need their own storage composition.
- `adjacency_entries` proves that duplicate-free exact successor and predecessor rows
  over the vertex enumeration contain two adjacency entries per arc.

The [sweep storage receipt](evidence/r04-sweep-space/receipt.json)
checks 893 statements across 419 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Link storage through the complete metered insertion

- **BFS:14.** `insert_metered_supported` carries sparse link support through the
  actual metered insertion. It covers the unchanged guard, each active stop,
  the repeated suffix and scratch release. `second_indexed_supported` and
  `suffix_indexed_supported` cover the intermediate sweep outputs.
- The scan trace now records the exact tree edit. The three changed source hashes
  have fresh verification. The previous receipt identifies its earlier commit.

The [complete insertion link-storage receipt](evidence/r04-insertion-space/receipt.json)
checks 903 statements across 423 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Persistent storage across mixed updates

- **BFS:14.** `delete_metered_supported` carries sparse support through the actual
  metered deletion from the initial detachment through the repair windows, sealing
  and reverse cleanup. It also preserves support on the unchanged path.
- `cut_storage` proves that the two link heaps and the order and boundary arrays
  fit in `6n` addresses and entries combined at every cut of the initialized mixed
  execution. `certificate_and_adjacency_bound` adds `2m` entries for the two exact,
  duplicate-free adjacency indexes. A link address can hold two pointers.

The [mixed-history storage receipt](evidence/r04-history-space/receipt.json)
checks 924 statements across 429 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Graph edits and deletion scratch

- **BFS:14.** `edit_correct` preserves exact successor and predecessor indexes through
  the two actual adjacency writes for at most 20 selected primitive units. `edit_peak` bounds
  the link and membership slots before, between and after those writes. The certificate
  step consumes the rows read from the edited indexes.
- `prepared_prescan_bound` counts the two tree link heaps, order and layer arrays,
  adjacency entries, candidate link and membership slots, and reverse log together in
  `8n+4m` after the actual deletion prescan, where `m` counts surviving arcs. The derivation
  separately bounds each pair of current and next frontiers by `2n` entries.
- `owner_buffers` bounds the actual two input row buffers by `2n` entries and all three
  lists by `4n` when the emitted list is included. The occupied forward and inverse numbering
  tables each fit in `n` entries during the certified insertion prefixes and reverse cleanup.

The [graph edits and deletion scratch receipt](evidence/r04-graph-space/receipt.json)
checks 952 statements across 437 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Indexed histories and the numbering lower-bound family

- **BFS:14 and BFS:37.** `initialized` builds the two indexes from the input adjacency and
  composes their actual edits with the checked certificate transition at every update.
  `history_cut` binds both sparse graph indexes to the persistent certificate bounds at
  every cut of this execution.
- **BFS:revised:numbering_witness.** For every `k` at least three, one insertion changes exactly one
  earliest parent and leaves all shortest distances unchanged. Two arcs enter the changed
  vertex. There are at least `k-1` distinct inverse slots that change under every admissible
  child-block order. The stored guard selects the actual indexed first sweep, which visits
  exactly `k` parents. The three earlier witness modules have current module headers and a
  fresh audit. Their frozen R17 source snapshots and receipt remain preserved.

The [indexed history and numbering witness receipt](evidence/r04-graph-history-and-witness/receipt.json)
checks 1005 statements across 442 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Metered deletion windows and adjacency writes

- **BFS:14.** `indexed_graph_delete_windows` binds the exact indexed graph edit to the
  actual metered deletion and each executed repair window. Each numbering table and
  each intermediate boundary array fits in `n` slots. The bound includes the array
  after the endpoint write and before a trim. A layer's output lists fit in `2n`
  cells including the retained owner blocks and the copies used at joins.
- **BFS:37.** `edit_frames` identifies the write addresses of both adjacency indexes.
  Each link set has at most three addresses. Membership and row sizes agree everywhere
  outside the selected pair and owner, respectively.

The [repair-window and adjacency-write receipt](evidence/r04-repair-window-space/receipt.json)
checks 1017 statements across 444 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Simultaneous space during deletion repair

- **BFS:14.** `metered_deletion_repair_space` uses the same edited graph and candidate index
  returned by the actual prescan. The owner trace carries sparse tree support and both
  numbering occupancies through each selected owner. The counted lists include earlier
  owner emissions, the current two rows and both arms' emissions and the front copy.
- `simultaneous_owner_peak` combines those owner records with both graph indexes, candidate
  records, the reverse log, the boundary array, and the per-vertex fields in `29n+6m`
  fixed-size records, where `m` counts surviving arcs. One link address stores two pointers.
  The initial append-before-unlink detachment has a separate `4n+1` tree-link bound.

The [simultaneous repair-owner receipt](evidence/r04-repair-owner-space/receipt.json)
checks 1026 statements across 447 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### One indexed tree-edge deletion through cleanup

- **BFS:14.** `indexed_deletion_through_cleanup` follows the actual indexed deletion from
  the prescan through the returned cleanup body and sealed array. During the prescan, each
  candidate table contains only edited-graph arcs and the reverse log stays within `n`. The
  current frontier fits in `n` cells while the next-frontier row buffers and tagged copies
  fit in another `2n`.
- The metered reverse cleanup keeps both numbering occupancies within `n` and bounds the
  possible temporary link duplication in each erasure by `4n+1` addresses in total. The actual
  seal uses at most `n` slots and the returned arrays and body are those of the audited execution.
  The earlier owner-stage receipt identifies the three changed sources at `b177f08fb1`.

The [deletion lifetime receipt](evidence/r04-deletion-lifetimes/receipt.json)
checks 1039 statements across 450 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Initialization and insertion scratch release

- **BFS:14.** `initialized_graph_space` bounds the two adjacency indexes at every arc
  registration, including the state between the forward and reverse edits.
  `initialized_fifo_states` bounds the registered order, position keys and level-end keys
  through the actual FIFO row scans.
- `pending_owner_space` bounds the queue journals and supported records together with the
  pending-row buffer, tree links and numbering at a certified pending-owner state.
  `indexed_insert_release_space` follows an insertion using the edited adjacency indexes
  to the actual queue release. Each clear keeps its remaining support within the unread
  journal suffix, and the result contains empty scratch.

The [initialization and insertion release receipt](evidence/r04-init-release-space/receipt.json)
checks 1054 statements across 452 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Indexed tree-edge deletion through publication

- **BFS:14.** The actual repair arm scans carry both numbering capacities at every visited
  state. Reparenting uses at most `4n+1` link addresses during the intermediate append and
  at most `4n` at the completed stages. The repair owner trace includes these checks.
- `indexed_tree_deletion_lifetime` connects the ordered graph writes, prescan, repair arms,
  boundary write and trim, and reverse cleanup to the published certificate of the same
  metered call. The published graph and certificate retain neither the candidate index nor
  the log, and the snapshot is independent of the deletion flags.
- The two superseded owner-module source hashes in the initialization receipt identify the
  sources at `98d601a256`.

The [deletion publication receipt](evidence/r04-deletion-publication/receipt.json)
checks 1062 statements across 455 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Boundary storage across the full indexed insertion

- **BFS:14.** `indexed_insertion_boundaries` follows the first, second and repeated
  sweeps of the same metered insertion using the edited successor index. The array fits
  within `n` endpoint slots at the write and after every tail pop. A shortest path to
  the written layer provides the capacity witness.
- Both numbering tables and the live queue records fit together at every sweep exit.
  The active path closes the same scratch recorded by the pre-release capacity proof.

The [insertion boundary receipt](evidence/r04-insertion-boundaries/receipt.json)
checks 1073 statements across 456 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Ordinary BFS work accounting and tree address frames

- **BFS:08.** `initialization_cost` relates the metered FIFO and linked construction
  to the actual valid initialized certificate. Its cost is at most
  `100 (1 + n + m)` unit-dictionary word-RAM steps on existing adjacency rows.
- **BFS:revised:accounting.** `indexed_update_accounting` charges both adjacency writes
  and the same metered insertion or deletion that produces the certified snapshot.
  The single work vector counts parent, child, cleanup, adjacency, layer, boundary
  and ancestor operations with multiplicity.
- **BFS:37.** `indexed_emit_frame` and `indexed_offer_move_frame` bound the tree
  addresses written by the actual local calls, including the ordered detach and
  attach substeps. Lifting frames through whole control and read loops remains open.

The [accounted calls receipt](evidence/r04-accounted-calls/receipt.json)
checks 1097 statements across 460 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Storage within indexed insertion owners and repeated sweeps

- **BFS:14.** `owner_fits` follows the actual linked-child cursor and pending row.
  Each selected successor scan and each tree move carries its own storage evidence.
  `suffix_storage` lifts this trace through the later owner ranges, queue rotations
  and the actual stopping point.
- `scan_records_fit` and `temporary_attachment_records` combine the listed
  live components in `36n+4m+1` fixed-size records, assuming the current graph,
  boundary and pending-row capacities. This includes the temporarily duplicated
  link and the materialized successor buffer at a scan prefix.

The [insertion owner and suffix receipt](evidence/r04-insertion-owner-space/receipt.json)
checks 1115 statements across 467 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Complete active insertion storage trace

- **BFS:14.** `first_sweep_storage` and `second_sweep_storage` cover the initial
  indexed sweeps, including the distinguished tail and head dispatches and the
  cached child counts used in their trailing ranges.
- `active_storage` puts the initial sweeps, queue rotations, boundary writes,
  pops, and any subsequent indexed suffix on one observed execution. The
  terminal observed body is exactly the body returned by `activeIndexed`.
  Joining the graph-index and certificate lifetimes into one numerical peak is
  a separate step.

The [active insertion receipt](evidence/r04-insertion-active-space/receipt.json)
checks 1123 statements across 474 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Ordinary BFS insertion record bound through publication

- **BFS:14.** `active_records` instantiates the simultaneous count throughout
  the actual first, second and later sweeps. It includes a live pending buffer
  during each materialized successor scan, intermediate tree moves, and each
  boundary write and pop. The listed components use at most `36n+4m+1`
  fixed-size records for a single live boundary array. Two live boundary
  arrays together store at most `2n` entries.
- `insertion_lifetime` uses the actual graph edit and its adjacency rows, and
  identifies the same metered result in the preservation and accounting
  theorems. It includes scratch release and both persistent cut capacities.

The [numerical insertion receipt](evidence/r04-insertion-lifetime/receipt.json)
checks 1138 statements across 478 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Mixed histories carry the ordinary BFS record bounds

- **BFS:08 and BFS:14.** The actual FIFO scan carries its `9n+1` bound on
  additional records. At every history cut the persistent certificate fits
  `12n` records. With both adjacency indexes the bound is `16n+4m`, with
  `m+1` allowed while the graph edit holds the prior certificate resident.
- **BFS:14.** The actual tree deletion counts predecessor and frontier
  buffers, resident indexes, both owner arms, reparenting intermediates and
  reverse cleanup in `35n+6m+1` records with one live boundary array. The
  earlier insertion proof gives the corresponding bound for insertion.
- **BFS:18–20 and BFS:revised:accounting.** `initialized_history_records`
  keeps the capacities, preserved invariants, graph edits and same charged
  calls on one history. `history_cut_records` recovers a certified bounded
  state and the two subexecutions at every split of the edit list.

The [mixed history receipt](evidence/r04-mixed-history-records/receipt.json)
checks 1170 statements across 489 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Published locality on initialized ordinary BFS histories

- **BFS:37 and S06.histories.** The insertion and deletion frames preserve
  forward and inverse BFS numbering through the old level of the tail and
  preserve the earlier level endpoints. Inactive calls keep the certificate.
  Tree-edge deletion preserves membership, parent and depth outside the old
  subtree. The linked-tree trace preserves all fields and links outside the
  addresses obtained from the actual insertion, detachment, repair and
  reverse-cleanup writes. The metadata footprint includes each emitted vertex
  key. Both edited adjacency indexes have their own frame.
- **BFS:27 and BFS:revised:accounting.** The metered deletion prescan visits
  exactly the old subtree. The ordered examined predecessor arcs and the keys
  of the old-parent walks match its charged adjacency and ancestor counts.
  The entry tests for candidate rejection stay in the adjacency charge.
- **BFS:34.** Queries use the same published certificates as the mixed history.
  Every split of the edit list supplies the shortest-path and reachability
  query laws at its actual cut.

The [published locality receipt](evidence/r04-published-locality/receipt.json)
checks 1206 statements across 494 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Ordinary BFS paper histories

- **S05.state and S05.insertion.** The FIFO and linking passes establish the
  complete initialized certificate. The indexed insertion is total and
  keeps the earliest-parent invariant and the numbered prefix in the
  corrected interval, including insertion to a previously unreached vertex.
- **S06.deletion and S06.histories.** The same deletion that is metered and
  published has the exact old-subtree prescan, repair windows and reverse-log
  queries. Complete mixed histories carry these read regions, the insertion
  read regions, the certificate and adjacency frames, and the invariant at
  each cut. The numbered-owner and successor-arc lists count insertion
  visits with multiplicity and match the metered output.
- **BFS:08 and the corrected accounting theorem.** The static FIFO has
  charge at most `20(1+n+m)` and additional state at most `9n+1` records.
  Registration of the already supplied adjacency entries and setup of
  the maintained certificate, followed by mixed updates, have total
  unit-dictionary charge at most `120(1+n+m₀) + 4116Σvolume`. The complete
  history uses a fixed finite vertex universe and exact simple adjacency
  rows. Graph-index writes are included in the update charge.

The [paper-history receipt](evidence/r04-paper-history/receipt.json)
checks 1230 statements across 500 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Ordinary BFS accounting, storage, queries and witnesses

- **S07.cost.** The [model and claim map](MODEL.md) specifies the exact seven
  counters on the metered call, the static traversal charge, the deferred
  depth writes and the numbering counterexample to the v1 affected-set bound.
- **S07.space_queries.** The same initialized history has its static FIFO,
  adjacency-registration and certificate-construction record traces, with
  bounded publication at every cut. The deletion candidate keys are bounded
  by the number of surviving arcs. Boundary overlap is charged to both arrays
  in the stated record model. The query theorem gives the actual constant
  reachability charge and exact shortest-path output cost at any cut.
- **BFS:13.** The metered examples check new discovery, disconnection, and
  internal reattachment after a new external entry. A general reachability
  lemma proves why such an entry is necessary.

The [ordinary space and accounting receipt](evidence/r04-paper-space/receipt.json)
checks 1241 statements across 502 modules on Lean `4.35.0-rc3`
with exact source hashes, statement types, allowed axioms and a fresh imported-kernel replay.

### Ordinary BFS claim reconciliation and fresh acceptance

- **S08 ordinary BFS.** The [claim map](PAPER_CLAIMS.md) matches every
  ordinary claim ID to the revised statement, declarations, hypotheses and
  exact computational model, with dispositions for the original bounds.
  The private appendix specifies graph registration, FIFO initialization,
  both adjacency edits, the insertion journals, and the two deletion arms
  against the indexed and metered definitions.
- **BFS:18–20, BFS:34, BFS:37 and BFS:revised:accounting.**
  `initialized_paper_cuts` returns one executed history and its exact
  accounting. At every split, its two subtraces keep the read and write
  evidence, the prefix invariant, occupied record bounds and certified
  shortest-path queries at the same stored cut.

The [fresh ordinary acceptance receipt](evidence/r05-paper-cuts/receipt.json)
checks 1,243 statements across 503 modules on Lean 4.35.0-rc3. It uses no
earlier build objects, preserves every previous ordinary root, and checks
the actual sources, types, allowed axioms and imported kernel. The shared
model reconciliation, LexBFS acceptance, combined S08 audit and publication
checks remain open.
