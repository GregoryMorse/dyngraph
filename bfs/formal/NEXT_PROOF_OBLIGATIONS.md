# Remaining work toward complete algorithm and manuscript verification

The functional composition gap is closed. CellUpdate is proved equal to
the scanning reference. The operational chain executes stored cut discovery,
draining, correction, row splicing, named seeding and recorded continuation.
CircularLevelCore constructs its initial state; CircularRawUpdate constructs the
affected input from maintained lists and updates the global order, both
indices, actual parent/level fields, child links and the actual boundary array. Correctness and the
selected charge concern that same execution.

The active whole-paper goal is not complete. FULL_VERIFICATION_GOAL.md
tracks manuscript claims; PRIMITIVE_MODEL.md states the cost units and
exclusions. The primary checker registers 1976 declarations and requires
fresh compilation, dependency auditing and kernel replay on pinned Lean
4.33.1. This count is an inventory, not a coverage percentage.

## Closed operational obligations

- Shared linked member/outer lists, ownership, computed neighbor grouping
  and ordered refinement, including empty cells and freshness.
- Persistent certificate records, exact logical footprint, parent/birth
  fields and both completed/live leaf indices through recorded search.
- Indexed cut discovery, memoized fringe grouping, subtree clearing and
  collapse, old-store draining/reuse and four-case boundary correction.
- Computed corrected rows and named seeding in the same continuation that
  has rooted-order validity, complete reachability and fresh history.
- Initial root isolation and complete stored search, without a supplied
  correct old store or runtime ghost shape.
- Selected-order links, vertex positions and cached lengths, actual old
  suffix/residue enumeration and replacement confined to old/new suffixes.
  Direct inverse-rank fields have coherence and exact absent entries.
- Parent/level construction, old-suffix clearing and ordered new-suffix
  writes, with first parents and shortest distances including old residue.
- Shared child links and explicit sentinel initialization, reverse old-suffix
  detachment and forward new-suffix attachment. Parent-before-child and the
  empty-child condition at detachment follow from the actual parent/order
  invariant; retained-parent equality is proved across the arc edit.

- A separate full-endpoint model, initialized and replaced using old/new
  suffixes, with last-position and dense-level semantics derived from shortest
  paths. It includes the final endpoint and is not the RawLevel state.

- The actual Python boundary convention, which omits the final open level's
  endpoint: indexed end truncation, root fallback and suffix stitching are
  proved and composed. Cut bounds follow from the stored trace, and retained
  level equality follows from the old/new search-state models.

- Selective head/first-hit parent and level fields, including same-parent
  level writes and newly unreachable cleanup, now replace whole-suffix field
  reconstruction in the executed pipeline. The deletion candidate scan is
  proved empty when removing the old first parent; the scan is still executed.
  Visited-parent and shortest-level conditions are derived from the actual
  computed order. The head pre-step precedes global-index changes; resumption
  reads the new index under the proved unchanged retained-cut predicate.

- Raw parent/presence/level fields, separate real-root membership and two
  owned child-list families now compose in the executed update. Transfers
  preserve arbitrary sibling order and clear removed occurrences. The head
  and first-hit procedures invoke these operations directly. Reverse cleanup
  derives leaf safety from actual old ranks, new reachability and executed
  fields. Initial outgoing discoveries derive first parents and levels; fresh
  childlessness justifies the empty depth-propagation traversal.

- Computed cleanup buckets from the actual stored residue, explicit array
  initialization and descending collection, with old-position keys justified
  after new-position writes to the shared index. First-hit tree maintenance
  reads the same retained-prefix predicate; filtered cleanup has derived leaf
  safety. Late stale-position clearing yields the same final position store.
  The complete BucketRawUpdate theorem uses these executed procedures.

- Indexed circular child lists with optional heads, exact vertex indices,
  payloads, cached lengths and cleared inactive null links. Their refinement
  preserves arbitrary sibling order. Real-root membership is derived from
  the actual root index. Initialization, selective tree edits and computed
  bucket cleanup compose in CircularLevelCore/CircularRawUpdate; reference
  states appear only in proofs. Retained-cut equivalence preserves both
  resumption state and charge while reading the shared deferred position map.

CircularLevelCore.create has selected charge <=4(89D_out+2D_in+86n+108).
CircularRawUpdate has selected charge
<=4(97D_out,new+12D_in,new+16D_out,old+251s+222) for a registered active edit.
Degrees mean supplied adjacency-list lengths over the affected registered
set, and s is its size. These are not physical runtime theorems.

## Next operational obligations

1. Connect initial discovery/certificate interleaving. The circular child-list
   operations and their full non-inert composition are now proved; no
   sentinel-to-circular translation remains between these procedures.
   Physical allocation, object identity and lifecycle remain a further layer.
2. Mutate adjacency sets and maintain rest flags, never-hit cache, inert/active
   dispatch and registration. Prove adjacency-list degree fidelity, derive
   dispatch conditions and preserve one state over arbitrary update sequences.
3. Prove physical storage lifecycle and total space: inactive records,
   allocation/reclamation, recycling and handle width. Function-store field
   counts do not establish closure-evaluation time or physical space. Include
   cached-chain registration and consecutive-registration bounds.
4. Derive expected time from the manuscript's representation assumptions.
   A deterministic charge under unit dictionary accesses is not a theorem
   about expected lookup cost. State the probabilistic model and prove the
   composition without assuming the desired total bound.

Acceptance requires one theorem on the complete operational update with
valid new state and the full suffix-sensitive bound, with all constructors
and preservation results in its dependency chain. Formalizing CPython is a
separate stronger claim; the model and finite comparisons do not verify the
shipped Python heap.

## Evidence and other claims

The original campaign covers 94,184 comparisons. The current stored campaign
covers 4,237 initial searches and 23,892 updates through CircularLevelCore and
CircularRawUpdate. It checks certificate, partition, indices, order, parent/
level, circular child lists and raw boundary-array state against independent
replay, queue-BFS distances and Python outcomes, including absent slots and
unregistered vertices. It covers every loopless graph on at most four vertices
with one computed old order per graph, plus 64 seeded and eight family cases
through eight vertices. It is not an exhaustive n=5 graph-update campaign or
a theorem about arbitrary update sequences.

Actual outgoing/incoming enumeration is supplied from Python and checked
before tree comparison. Exact parent/level and sibling-order comparisons
cover 18,005 same-order updates; 5,887 different valid tie orders are checked
independently. All 23,195 preexisting removed Python handles have null links.
All 23,892 updates compare the Lean deletion stream with actual Python
Tree.remove_node calls, covering 8,308 deleted vertices. Actual bfs_level
arrays also agree, including across different valid tie orders.

The maximum selected charge/bound ratio is 0.190206, using the circular
program's factor-four bound. The numerator excludes physical allocation and
is not a Python instruction or latency count. This finite evidence neither
proves asymptotic complexity nor verifies the Python interpreter or heap.
The primary reports retain source fingerprints and fresh-build evidence.

The transposition statement bridge is now registered in the main development:
complete rooted orders for the exact four-vertex counterexample, non-equivalence
and impossibility of a flat cell assignment. Component concatenation is also
proved in both directions using independently defined classical label-maximal
search and the existing RootedOrder. It includes the empty graph and arbitrary
component-block order. The separate dynamic component registry, split/merge
handling and rebuild accounting remain obligations.

The label-class and selection-time slice interface is now checked through
actual completed certificate nodes, including root/singleton/pop-rest formulas,
intervals, laminarity and distinctness. No two selected vertices contribute
the same slice. Exhaustive root/singleton/pop marking is now computed and proved by
SliceMarkProgram, including output order, uniqueness, slice meaning and linear
structural counts. SpanAnnotation supplies a recursively correct numerical
annotation pass with exactly one visit per certificate node. ProjectionProgram now computes the ordered inclusion tree and removes event
fields; ProjectionCorrect establishes its graph-slice meanings, intervals,
root, unique output and nearest proper-inclusion children. ProjectionCost
proves the combined linear charge for this same computation. LeafConvention
checks the first-vertex-leaf conversion and its linear cost. StarGraph and
StarCount derive the actual rooted-star slices and quadratic member output;
StarEnumeration computes those exact lists with a quadratic structural
charge. The prop:proj enumeration remark is covered.

SeparationGraphs now instantiates the two concrete graph executions and the
computed projection, including the distinguishing hit event, actual arc
deletion, shortest-distance and reachability divergence and exact valid
updated orders. VerifierSuite now checks the event-tree verifier and its
three recoveries in the valid-order domain. Supplied leaf/rest pointer
maps, physical cost and the traversal-size convention still need reconciliation.
The actual-star un-memoized walk is checked by StarTree, StarWalk and StarWalkCost. The ordered projection procedure and its linear structural
charge are now checked.
The partition-refinement conjecture remains open. Empirical timings, novelty
and attribution need separate evidence. A human graph-algorithms referee and
a public pinned artifact remain separate publication actions.

The actual-star walk packet derives the computed certificate and exact
post-root starts, then proves n(n-1)/2+n-2 independent visits and <=3n-5
memoized visits with identical answers for n>=2. This closes that local
remark, not the physical storage or expected-time obligations above.

## Event-tree verifier and recoveries

VerifierSuite.results composes the checker and all three recoveries.
NamedVerifier records a supplied valid order through actual stored operations,
extracts the real heap/member links, and accepts exactly History.Equiv to the
canonical event tree. Its selected charge is <=80m+115n+8W+77, including graph
measurement and extraction; W counts candidate node/cache/cell payloads.
A positive result yields the order (<=5 nodes+2), every specified-time
partition (<=12W), and the checked slice projection. See PRIMITIVE_MODEL.md
for the procedures and units. Supplied pointer maps, arbitrary alleged-order
validation and physical/expected cost are outside this theorem.
prop:verify remains partial; the whole-paper goal remains active.


The complete supplied-certificate checker is CandidateCertificate, with
map domains derived by CandidateRest and a promised-size linear selected
bound in CandidateBounds. It extends VerifierSuite; see PRIMITIVE_MODEL.md.
The full mathematical verification goal is still active.
