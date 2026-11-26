# Lean verification

The current mathematical proofs use Lean 4.35.0-rc3, compiler commit
470d5ce1400764999581fd26d5d72b00d990b0f4. The two claim maps identify the
complete initialized pseudocode, the stated computational models and the
fresh source and kernel receipts for the corrected manuscripts.
[Ordinary BFS](ordinary/PAPER_CLAIMS.md) · [LexBFS](paper/LEXBFS_CLAIMS.md) ·
[Release checks](../PALOMAR_PACKAGING.md)

## Historical component and adapter coverage

Several core results are machine-checked in Lean 4: the replay/four-point
characterization, the boundary correction and history equality up to
leaf-member permutation, completeness and validity of a functional update,
the certificate-size bound, the suffix event charge, a stored-access fringe
procedure with an explicit operation charge, and the $n\ge5$ directed
instability theorem with its in-place write lower bound. The shipped Python
implementation, its state refinement, and the expected suffix-sensitive
update-time theorem are not formally verified.

[FULL_VERIFICATION_GOAL.md](FULL_VERIFICATION_GOAL.md) and
`completion_2026-10-11/` record the earlier development stages. Their 4.33.1
reports and source pins apply to those stages. The component inventory at
that time contained 1,976 declarations, including supporting lemmas.

## Reproduce

From the repository or extracted supplement root:

    python lnf/formal/tools/memory_exec.py --stats lean_memory.json -- python bfs/formal/check.py --output lean_check.json
    python lnf/formal/tools/memory_exec.py --stats lean_reference_memory.json -- python bfs/test_lean_reference.py --output lean_reference.json
    python lnf/formal/tools/memory_exec.py --stats lean_stored_memory.json -- python bfs/test_lean_stored.py --output lean_stored.json
    python lnf/formal/tools/memory_exec.py --stats lean_candidate_memory.json -- python bfs/test_lean_candidate.py --output lean_candidate.json

All accept --lean PATH and must run through the same outer memory runner.
It serializes verification with a shared mutex, caps aggregate committed
memory at 1.25 GB, caps each child working set at 350 MB and allows at most
four children. These stricter limits leave headroom below the requested
2 GB total. Every Lean invocation additionally receives --memory=2048 -j1.
The launchers refuse verification without the inherited quotas.

check.py copies sources to a fresh directory,
compiles with warnings as errors, audits every declaration's dependencies,
and runs the bundled leanchecker --fresh --verbose on every maximal
project import closure. The union is checked against all project modules;
the import-only All aggregator is also source-compiled. Dependency and
complete-type queries use scoped batches to remain within the mandatory
memory quota. No project olean is
trusted. Only propext, Classical.choice and Quot.sound are admitted as
standard dependencies. No project admissions, custom axioms or native
decision proofs are permitted. Replay uses the same Lean kernel
implementation, not an independently implemented checker.

The report contains source hashes, module names, source-header excerpts,
compiler-printed full theorem types and compiler/kernel logs. Use the full
types when reviewing hypotheses; a header excerpt may end at a let binder.

## The composed functional update

CellUpdate.update now invokes FringeProgram.reconstruct, CellBoundary.run
and CellCompletion.finish. The returned cells are consumed in this checked
pipeline. CellBoundary uses instructions containing only old event shape
and empty-side flags, and proves the exact corrected fringe. CellCompletion
works on explicit cell lists without rescanning a history tree at each
pivot. CellUpdate.update_eq proves equality of the complete resulting order,
history and parent function with VerifiedUpdate.update. update_correct
then derives rooted replay, exact coverage, fresh-equivalent history,
first-predecessor parents, four points and the existing BFS connection.

The old complete order and stored history are hypotheses; a correct new
order or new state is not. The finite universe is registered and contains
the root, the updated graph is closed on it, and the changed tail occurs
in the old order. History.Equiv permits permutations inside leaf member
lists while preserving event topology, pivots, times and caches.

This closes functional composition. It does not establish whole-update
efficiency. The intermediate definition still computes scanning compile/
attach views, uses list-based refinement and a seen-list reachability test,
and materializes history and parents through the reference operations.
PRIMITIVE_MODEL.md identifies exactly what the separate 16s+8e charge
counts. State refinement and the complete expected-time theorem remain open.

## Indexed neighbor refinement

IndexedLinks gives a shared heap of next/previous fields, a cyclic sentinel
list invariant, and a read/write instruction language with an evaluator.
The same programs have both correctness and exact field-count theorems:
unlink uses 4 instructions, insertion uses 5, moving between two disjoint
lists uses 9, and initializing an empty sentinel uses 2. Frame lemmas show
that unrelated represented lists survive the edits. Empty-source and
empty-destination cases are included.

IndexedSplit.transfer executes one such move for each supplied hit vertex.
Its proof derives the exact residual list, the destination's visit order,
and 9k field instructions for k hits. split_correct_cost connects those
lists to the hit/miss sets, and partition_output/cellwise_front preserve the
ordered partition's legal front choices up to within-cell permutation.
List erasure/filtering occurs in these specifications, not in transfer's
instruction program. The local theorem requires a distinct enumeration of
the cell's hits. NeighborGroups now establishes that condition from the
actual adjacency list and maintained owner index.

IndexedOwners proves preservation of the owner-to-cell relation.
IndexedCells joins it to the shared member heap; deletion, insertion and
movement preserve all cells. IndexedRefinement composes member transfer
with outer-cell insertion and removal of empty misses. NeighborSweep
computes groups from adjacency and traverses only those touched cells.
Fresh handles come from a maintained counter proved to exceed all current
live handles. NeighborOrder.refine_correct_cost proves that this SAME
program produces an ordered partition equivalent to Partition.refine up
to permutations within cells, and charges at most 40d selected primitives,
where d is the supplied adjacency-list length. Correctness and cost are
joined at the complete single-pivot refinement stage.

## Indexed continuation and its update connection

IndexedSeed constructs a valid ordered partition from the supplied cells,
with a selected charge at most 15s. IndexedFront selects and removes the
first live member, including removal of its empty cell. IndexedReach tests
reachability from incoming neighbors using an indexed seen store. The
actual IndexedCompletion.finish program composes these operations with
NeighborSweep.refine, and has both a correctness theorem and a linear
charge theorem. It computes a complete suffix, stopping exactly when no
reachable vertex remains. Its executable state does not contain a history
tree or retained-prefix list to scan.

IndexedResume.resume joins seeding and continuation in one program.
complete_prefix_correct_cost proves a complete legal order and an implicit
fresh-equivalent history, and bounds the same program's selected charge by
40D_out+2D_in+41s+6. Here s is the number of initially remaining registered
vertices, and D_out and D_in sum their outgoing and incoming adjacency-list
lengths. PrefixVisited derives the seen-store view from an existing old
position index and the cut; retained-prefix enumeration is unnecessary.

IndexedUpdate.update connects this program to CellUpdate.correctedCells
and that old position view. Its update_correct_cost theorem derives order
correctness after the arc edit and the same seeding/continuation bound.
The existing corrected-cell preparation still computes scanning metadata
views, excluded from this charge. The theorem's history is a specification,
not a claim that IndexedUpdate mutates a stored certificate. The stored
continuation below adds recording to its own executable pipeline. Auxiliary
parent/child/level and global order/position stores,
physical allocation/reclamation, inert dispatch, registration, overall
space and expected time remain open. PRIMITIVE_MODEL.md defines the units.
This is neither a Lean closure-evaluation bound nor a CPython heap proof.

## Persistent certificate records

CertificateHeap represents a certificate by persistent handles and bounded
node records: parent, birth time and either a live partition-slot reference,
a completed vertex/time, or event kind/time/child handles. Neither a subtree
nor an internal member cache is stored in a node. CertificateContext is a
ghost proof device for lifting an edit at a known leaf to the whole tree;
mutation programs never traverse it or renumber retained nodes.

CertificateRecord constructs the initial single leaf and proves local
event recording and singleton completion preserve the stored tree,
distinct handles, parent ordering and allocation counter. CertificatePop
actually composes a partition pop with certificate recording, proves its
whole-history interpretation equals History.pop, and bounds the selected
charge by 27. CertificateHit similarly composes partition splitting and
hit-event recording with charge <=12k+19 for k hits, preserving the event
up to leaf-member permutation. Empty misses, hit-all events, singleton
hits and singleton pops are included.

CertificateFootprint proves initialization and those edits preserve an
exact allocated-node footprint. Its recorded_storage_bound transfers the
2(n+m)+3 certificate-size result to the number of stored node records,
given the recorded-history representation. StoredCertificateWalk derives
parent decrease and the post-cut node cover from this actual store and
proves visits <=s+2e. StoredCertificateFringe runs FringeProgram.reconstruct
against its fields and proves exact target grouping and charge <=16s+8e.
It does not call CertificateIndex.compile or enumerate to make this view.

The local programs above receive a leaf handle. CertificateCellMap now
maintains an exact slot-to-node map, including empty miss leaves.
CertificateMachine derives each actual lookup from that map, and preserves
slot freshness against all leaves. CertificateSweep computes hit groups
from adjacency and ownership and records every touched cell once. Its
same-program theorem proves whole-history refinement and charge <=50d.
CertificateMachinePop joins front removal, mapped lookup and certificate
recording with charge <=30. No target leaf handle or new history is supplied
to either executable operation.

StoredCompletion.finish actually calls these recording operations. Its
projection equals IndexedCompletion, and its separate representation proof
shows that its final heap interprets the computed replay. StoredFinish's
complete_prefix_correct_cost proves legal complete output, exact reachable
coverage, stored-history equivalence to fresh replay, node count <=2(n+m)+3,
and a charge <=50D_out+2D_in+40s+6 for this SAME continuation. Its
recorded_event_charge instantiates the affected-set event bound on that
actual resulting store. This is a complete stored-certificate continuation
from a valid boundary state, not yet a complete dynamic update.

CertificateLeafMap additionally supplies exact completed-vertex indices
and a lookup combining those indices with ownership and the cell-node map.
The returned handles identify actual leaves for live, unreachable and
completed vertices. LeafMaintenance preserves this index through the
computed pop and complete refinement pass. LeafCompletion.finish includes
those edits in its continuation and proves correctness, maintained leaf
lookup and charge <=50D_out+2D_in+45s+6. Its unconditional projection is the
stored continuation above, with exactly five additional normalized units
per completed vertex. LeafInput prepares actual leaf handles for a supplied
vertex enumeration with a separate proved charge of 5s.

StoredCut now proves that parent walks on those actual handles reach the
cut cells, without dense reindexing. StoredFringeInput derives their ordered
labels from legal stored replay. StoredFringeProgram actually composes leaf
lookup, memoized walks and stable grouping: it returns the exact cut-root
handles and ordered member lists with charge <=21s+8e, including the 5s
handle preparation. Here e counts post-cut events. The input is the old
suffix followed by the stored live-cell enumeration; constructing this
enumeration from maintained global order/residue stores remains separate.

CertificateReclaim.clear follows child fields and deletes exactly a
subtree's node records, cell entries and completed-vertex entries, preserving
everything outside those sets. Its charge is <=4q for q nodes. Fuel is
derived from the maintained address bound, without counting the subtree
first. CertificateCollapse saves the root header, clears the subtree and
restores a cell at the same root handle and parent/birth fields, with charge
<=4q+4. StoredCutForest proves the maximal nonempty cut subtrees disjoint
and their total node count <=c+2e for c cut cells.

These operations now compose into StoredCutRestore.restore. RecordedSupport
derives nonempty event subtrees from actual recording. CollapseStore,
CollapseMaps and CollapseView preserve the whole node store, exact footprint,
both leaf indices and fresh slots, including empty retained leaves. CutLoop
executes the supplied cut groups, and CutRebuild proves the exact cut history.
CutSeeding identifies its cell contents with the lists actually built by
IndexedSeed. CutPartition joins these into a valid joint representation.
StoredCutRestore actually feeds stored fringe discovery into this same
collapse/seeding procedure and proves exact cut history, ordered cells and
charge <=51s+16e+6, including discovery. No collapsed heap or correct output
partition is supplied as a contract. Here s is the supplied old suffix/residue
enumeration length and e counts post-cut events.

StoredCutReuse.restore now retains the existing member and outer stores.
IndexedDrain removes their live members using actual front operations;
IndexedDrainBound derives a sufficient budget from the old partition and
certificate, with charge <=18s+2. CutCollect records each new cell's actual
slot, and NamedSeed inserts the held members at those explicit identifiers
into the drained stores. This same restoration procedure has exact cut
semantics and charge <=69s+16e+8. Its certificate heap, cell-node map, completed
index and slot counter are proved equal to the earlier restoration's fields.
No whole member/outer-map replacement is performed. The larger coefficient
includes actual draining work; it is not a new runtime measurement.

BoundaryProgram.repair now executes indexed target discovery and actual
local node/list correction. BoundaryClassified derives the last retained
pivot's hit/miss classes from recorded replay; BoundaryLocate searches the
held fringe rows and reads the maintained leaf/parent indices. Its selected
fragment and member lists are computed, not supplied to the repair program.
BoundaryLocal clears only that one- or three-node fragment and installs the
edited cell/event at the same root. Both indices, the exact footprint, slot
freshness and the whole interpreted history are preserved. The four cases,
including singleton hits and empty misses, are covered. The same program
has charge <=13s+71, where s is the active cut-fringe member count.

BoundaryAssemble now splices that replacement into the whole held fringe
in order. BoundarySeed consumes the computed rows and rebuilds the joint
indexed partition. CutPending exposes the actual drained stores and cut
rows before seeding, so StoredBoundary.correct joins cut preparation and
correction without constructing an intermediate partition that would be
discarded. StoredUpdate.update then invokes LeafCompletion on this computed
boundary and the position-derived prefix seen view. This is one executable
cut/correct/resume pipeline, including both leaf indices and actual history.

StoredUpdate.update_correct_cost proves complete valid output, exact reachable
coverage, fresh-replay correspondence and the actual stored-node bound.
StoredUpdateBound.core_affected_charge eliminates old event count using
the recorded certificate: the same execution charges at most
50 D_out,new + 2 D_in,new + 16 D_out,old + 151 s + 102.
Here U is the registered set outside the retained prefix, s=|U|; the new
degree quantities are sums of the supplied adjacency-list lengths on U,
and the old quantity is the registered-graph outgoing-degree sum on U.
The theorem covers a registered head outside the prefix and a reachable
changed tail in the old order. No corrected state or desired total cost
is supplied. The old suffix/residue enumeration and valid position index
remain inputs; their efficient maintenance is not part of this charge.

OrderUpdate now constructs that input from maintained order/partition
links and obtains the cut position from its vertex-position index. It also
writes the resulting global suffix. The additional StoredMain adapter
executes this chain through CircularRawUpdate after CircularLevelCore.create builds its stores.
The original differential adapter retains its IndexedUpdate scope. Physical
allocation, handle recycling/width, total stored space and expected whole-update time are also
outside this checkpoint. IndexedUpdate still uses its earlier order-only
continuation.

## Constructed initial state and stored search

InitialState.create computes V.erase r, creates the root-isolated certificate
and seeds its explicit member/slot rows into the indexed partition. The
proof gives the complete joint representation, empty completed-leaf map,
exact Size.initial history and charge <=15n+25. InitialSearch then selects
the root through the actual indexed front, advances it and invokes
LeafCompletion. The same execution computes a complete rooted order,
exact reachability, fresh-equivalent stored history, both indices and the
stored-node bound. Its selected charge is <=50D_out+2D_in+61n+75, including
the vertex-list length traversal used for fuel. The degree quantities here
sum the supplied list lengths over all registered vertices.

StoredExecutable.update takes an existential representation proof rather
than a runtime ghost shape. Its update_eq theorem is definitional equality
with StoredUpdate, including every output field and the charge. The
support proof for tests is derived from InitialSearch.search_correct_cost;
it does not assume or construct a correct old store by reference replay.
This closes initialization of the order/history core. OrderCore additionally
constructs selected-order links, vertex positions and a registered-size
counter, as described below. Other auxiliary/global stores remain.

## Maintained order, positions and constructed update input

OrderCore.create builds the certificate machine and then the complete
selected-order links, vertex-position index and size counter. Its same
execution has a joint Model and selected charge <=50D_out+2D_in+70n+82,
including the explicit traversals used to obtain stored lengths.

OrderUpdate reads the pivot position from that maintained index, reads the
old suffix from its order handle, and reads residue members from actual
partition links. PartitionIdentity derives exact agreement of the live
partition with its own stored certificate fringe; this equality is not an
extra input assumption. StoredEnumeration constructs the ordered input
with a charged append. After StoredUpdate computes the new suffix, the
program cuts the global list with two link writes, appends the new suffix,
clears old suffix positions and writes new ones. It does not scan or
renumber the retained prefix. OrderUpdate.update_correct_cost proves a
complete new rooted order, canonical stored replay, all these invariants,
the stored-node bound and charge
<=50 D_out,new+2 D_in,new+16 D_out,old+170s+123 for this same program.

This closes maintained suffix/residue enumeration and the linked-order/
vertex-position interface for registered active updates.

## Both direct order indices

RankStore implements direct rank-to-vertex fields with sequential suffix
writes and numeric clearing. Its invariant identifies every selected rank
and requires absent entries at zero and beyond the order. Replacement
preserves all prefix entries and clears stale suffix ranks. RankIndex proves
that rank i contains v exactly when v's position is i, under the maintained
order invariant. This is derived from the two store specifications.

RankCore.create constructs this additional store with the existing core;
its same-execution selected charge is <=50D_out+2D_in+72n+84. RankUpdate
executes OrderUpdate and the rank suffix replacement, preserves the joint
invariant and stored-node bound, and has selected charge
<=50D_out,new+2D_in,new+16D_out,old+174s+129. Rank input/output is read and
written by this program, not supplied as a correct result.

Both indexing directions from Section 6.1 are now represented as indexed
fields. Physical array/dictionary storage costs remain separate. Graph
adjacency mutation, rest/cache bookkeeping, mutable BFS parents/children/
levels/boundaries, inert/registration dispatch, physical storage lifecycle
and expected dictionary costs are still open.

## Retained prefix and indexed parent selection

PrefixLevels derives equality of first parents and shortest-path levels on
a common valid prefix when the changed arc's head lies outside it. It does
not assume level equality. RankPrefix.update_retains_prefix connects these
results to the actual suffix computed by RankUpdate and derives existence
of the new shortest-distance function from the complete rooted order.
This supplies the concrete level-preservation interface for lem:prefix.

PositionMinimum scans incoming neighbors through maintained vertex positions.
FirstMinimum identifies its least present rank with the first matching vertex
in the selected order. IndexedParent.compute reads that rank through the
inverse index, treats the root explicitly and returns the exact ParentState
first predecessor with local charge <=4d+3 for input-list length d.
IndexedParent.bfs_parent derives the parent-distance relation. None of these
theorems assumes the desired parent or minimum as a caller contract.

AuxStep now invokes this selector and writes actual parent and level fields.
It proves the selected predecessor is already in the settled prefix before
reading that predecessor's stored level. AuxRun composes these steps along
the computed suffix, preserving exact first-parent values and actual shortest
distances with charge <=4D_in+9q for suffix length q. AuxFields explicitly
clears both fields on the old suffix and keeps unsettled/residue values absent.

AuxCore.create initializes these fields with the maintained core, with charge
<=50D_out+6D_in+81n+88. AuxUpdate gathers and clears the old suffix, executes
RankUpdate and fills fields on its actual computed new suffix. Prefix values
are transported using RankPrefix's proved parent/level equality. Its joint
model, stored-node bound and selected charge
<=50D_out,new+6D_in,new+16D_out,old+189s+134 concern this same execution.
No old parent is required for a vertex entering from the residue.

The earlier adapter executed this parent/level program inside ChildrenCore/ChildrenUpdate
and inspects actual fields, including absent entries and retained values.

## Maintained child lists

ChildrenLists describes all child lists on one next/previous heap, with a
stable vertex-labelled sentinel for each parent and one member address per
child. The filtered selected order is a specification; the mutation program
does not scan that order or the parent's siblings. ChildrenEdit proves removal
and insertion with frames for every other parent's list. ChildrenRun removes
the old suffix in reverse order and attaches the computed new suffix forward.

ChildrenBridge derives parent-before-child from the actual maintained parent
fields and rooted order. Its last_childless theorem proves the empty-child
condition at each reverse detachment; this is not a supplied invariant field.
It also derives equality of retained parent fields across the arc edit.

ChildrenCore.create initializes the sentinels and attaches the actual computed
parents, with selected charge <=50D_out+6D_in+91n+92. ChildrenUpdate detaches
using old parent fields, invokes AuxUpdate, then attaches using its new parent
fields. The same execution preserves the joint state and stored-node bound,
with selected charge <=50D_out,new+6D_in,new+16D_out,old+205s+139. Newly
reachable residue vertices and emptied child lists are included.

The Level layer below composes indexed boundaries with this child program.
Graph/rest/cache dispatch, physical storage and expected costs remain separate.
These results do not establish Python heap refinement or the paper's full
expected runtime theorem.

## Indexed level boundaries

LevelValues reads the actual stored levels and derives shortest-distance,
monotonicity and retained-prefix properties. LevelStore maintains indexed
endpoints and a height counter. Its trim clears level keys encountered in
the old suffix and restores the cut endpoint. LevelRun fills the computed
new suffix, updating each vertex's level endpoint to its current position.
No retained-prefix scan is executed.

LevelCore.create composes this with all earlier stores, with selected charge
<=50D_out+6D_in+95n+94. LevelUpdate composes trimming, ChildrenUpdate and the
new fill in one execution, preserving the joint model and stored-node bound
with charge <=50D_out,new+6D_in,new+16D_out,old+215s+150. The cut position is
read from the maintained index; the caller supplies neither new boundaries
nor a monotonicity or distance certificate.

LevelShape derives consecutive nonempty BFS levels. LevelEndpointSpec proves
that every stored endpoint is the last position of that level: all preceding
positions have level at most that value and all later positions have larger
level. The model uses indexed writes and old-suffix key clearing. Python uses
endpoint-tail popping; this is a functional operational variant, not a proved
instruction-by-instruction correspondence with Python.

Graph adjacency mutation, rest/cache dispatch, registration, physical storage,
expected costs and other manuscript obligations remain. The canonical
verification sentence above is unchanged.

## Actual boundary-array convention and operations

Python's bfs_level starts with [1] and appends an endpoint when leaving a
non-root level. It omits the final open level's endpoint. Thus a root with
two leaves has [1], whereas the full-endpoint LevelStore model above has
endpoints [1,3]. The earlier model's theorem remains valid for its stated
encoding; it did not prove literal equality with Python's array.

BoundaryTrace specifies the actual emitted sequence. BoundaryArray uses
one-based slots and a cached count; slot 1 represents Python array index 0,
and slot 0 is absent. BoundaryTrim pops only from the end until
the last value is below the retained-prefix length, restoring [1] if empty.
BoundaryAdvance executes the resume's transition and duplicate-entry checks;
BoundaryResume stitches the computed suffix. The proofs derive the cut and
emitted positions from the old trace. No grouped cut, replacement array or
boundary monotonicity contract is supplied to the update theorem.

RawLevelCore.create and RawLevelUpdate compose these operations with
ChildrenCore/ChildrenUpdate. The actual stored shortest levels imply equality
on the retained prefix. Initialization has selected charge
<=50D_out+6D_in+104n+102. The same update execution preserves the joint model
and certificate-node bound with charge
<=50D_out,new+6D_in,new+16D_out,old+226s+162. It neither scans the retained
boundary prefix nor copies the complete boundary array.

This closes the boundary encoding and tail-operation gap in the functional
pipeline. SelectiveRawUpdate reuses these boundary proofs with selective
parent/level fields; VirtualRawUpdate additionally composes the concrete
virtual-root tree below. Graph/rest/cache dispatch, registration, physical
storage and expected representation costs remain separate.

## Earlier selective parent and level field program

SelectiveUpdate replaces suffix-wide parent/level clearing and incoming-minimum
reconstruction with the changed-head pre-step, first outgoing hits, and cleanup
of newly unreachable old vertices. It computes the cut and head edit before
the maintained order update changes the indices. The first-hit continuation
then reads the new index, whose retained-cut predicate is proved unchanged.
No correct new parent map, distance map or replacement field store is a runtime
input. FirstHitGraph derives the visited-parent and first-hit distance facts
from the valid order produced by RankUpdate; SettledLevels derives the initial
level invariant from the actual old state. Residue vertices are included.

The deletion incoming scan is executed. DeletionPrefixScan.actual_scan proves
its result is none when the deleted edge was the old first parent: an earlier
surviving predecessor would contradict that old first-parent property. The
first-hit program retains settled parents, preserves already-hit/visited
fields, and includes the same-parent level-only branch. FirstHitCleanup clears
only old suffix vertices outside the new reachable order, in reverse old order.

SelectiveUpdate.update_correct_cost proves the complete new parent/level
model together with the maintained order/history model and selected charge
<=67D_out,new+12D_in,new+16D_out,old+185s+150. SelectiveChildrenUpdate wraps this
with the existing canonical child heap; SelectiveRawUpdate additionally
truncates and stitches the actual boundary array. This earlier program was
executed at checkpoint 1166 and has selected charge
<=67D_out,new+12D_in,new+16D_out,old+222s+178.

That earlier child wrapper detaches/rebuilds suffix child links. It does not
represent retained sibling order, detached virtual-root children or the separate
real-root child index. VirtualRawUpdate below replaces that wrapper. Parent values here are logical real
parents; none is not identified with every raw root pointer. Physical heap
refinement, graph/rest/cache dispatch, registration, storage lifecycle and
expected representation costs remain open. These selected charges are not
latency or allocation measurements. The earlier reconstruction theorems remain
available for their own procedures; they are not identified with selective
execution merely by equality of final specifications.

## Reference selective tree program

VirtualLevelCore.create and BucketRawUpdate.update form the reference for
the circular program below. Their state contains the abstract raw-parent,
level, presence and real-root fields, two indexed child-list families, the
maintained order/history stores and the raw boundary array. VirtualCore.project
normalizes a dummy root pointer to no real parent. There is no second,
separately maintained logical parent/level store.

Child occurrences belong to their owner, so append-before-remove transfers
can temporarily hold distinct occurrences of one vertex. OwnedChildRelease
unlinks an occurrence and clears both links to their neutral self encoding.
VirtualEdges implements the separate real-root index, root-edge removal,
virtual-root attachment and non-root transfer. VirtualPrepare and
VirtualReparent run these edits inside the head and outgoing first-hit
procedures. Arbitrary existing sibling order is retained by these operations;
the program does not detach and canonically rebuild all suffix child lists.

VirtualCleanupInput derives the cleanup invariant from the actual old order,
the computed new order and the executed first-hit fields. Dead vertices retain
old parent ranks, every live child has a live parent, and reverse old order
therefore makes each removed vertex childless. VirtualCleanupRun executes
the removals and proves equivalence to the logical cleanup. Leaf safety and
strict parent-rank decrease are derived, not supplied output contracts.

VirtualTreeInit constructs the tree by outgoing first-discovery passes over
the computed initial order, starting from the root-only tree. The proof derives
first parents and shortest levels from this execution. VirtualFreshLeaf proves
each freshly attached target has an empty child list, justifying the absence
of descendant work in Python's initial depth propagation. Python interleaves
these discovery steps with certificate processing; a full instruction-level
interleaving/heap refinement is not claimed.

The checked reference VirtualRawUpdate composes these tree operations with the stored cut/correct/
resume update and boundary truncation/stitching. Its theorem proves the new
complete state model, stored certificate-size bound and selected charge for
that same execution:

    charge <= 97 D_out,new + 12 D_in,new + 16 D_out,old + 233 s + 207.

Initialization has selected charge <=89 D_out(V)+2 D_in(V)+86|V|+108.
Here s is the registered affected-set size; degrees are supplied adjacency
list lengths over that set. No correct new tree or replacement field map is
supplied as an input.

This reference uses total-map indexed fields and explicit sentinels. The
circular program below refines its ordered list contents with optional heads,
indexed node handles and cleared null links. Object allocation/reclamation
and dictionary implementations remain a separate representation layer. The computed
functional bucket stream is now proved equivalent to reverse old-suffix
cleanup by the pipeline below. Python stream agreement is separately tested.
Graph/rest/cache dispatch, registration,
storage lifecycle, expected costs and the other manuscript ledger entries
remain open. These are selected-operation bounds, not CPython latency claims.

## Computed bucket cleanup in the complete update

BucketRawUpdate is the bucket-cleanup reference for CircularRawUpdate. Its
56 supporting and composition theorems entered the primary chain at the
1338-declaration checkpoint, preserving the preceding 1282 declarations.

DeferredGlobal/DeferredOrder/DeferredRank write the new positions while
retaining stale positions until cleanup. The cut, old count and prepared head
are computed before these writes; no full old-position snapshot is passed to
the cleanup. DeferredPrefix and VirtualPositionFrame prove that the shared
index gives the same retained-prefix test, first-hit result and selected
charge as the reference index with obsolete positions already cleared.

CleanupResidue enumerates the actual stored residue. CleanupBuckets explicitly
initializes the bounded bucket array, fills it by old suffix position and
collects in descending position order. CleanupBucketInput and
CleanupPositionFrame prove the computed stream is exactly the old suffix in
reverse order filtered to newly unreachable vertices, even after new positions
have been written. CleanupFilterSafety derives leaf safety for that filtered
stream from the actual cleanup invariant. BucketTail removes those nodes and
clears their positions. BucketFields and BucketUpdate compose the result;
BucketRawUpdate adds the boundary tail operations. The new state, stored
certificate-size bound, deletion stream and charge concern this execution.

    charge <= 97 D_out,new + 12 D_in,new + 16 D_out,old + 251 s + 222.

Here s is the registered affected-set size; adjacency volumes have the same
meaning as the preceding bounds. This is a deterministic selected-operation
bound, not expected physical time. Python object identity, allocation,
graph/rest/cache dispatch, registration and the probabilistic representation
model remain separate obligations. Circular-list translation is composed below.

## Circular child lists in the primary update

StoredMain executes CircularLevelCore.create and CircularRawUpdate.update.
Their 166 supporting and composition declarations are now registered in
All/check.py. That integration brought the primary inventory to 1504. The previous 1338
algorithm declarations and all 166 circular declarations retain their checked
proof-source bytes; only the aggregate import module changes.

CircularIndex maintains optional heads, circular next/previous links, payloads,
cached lengths, fresh logical handles and exact vertex-to-node indices.
Removal clears inactive links to none. CircularRelation proves agreement with
the reference's ordered vertex rows. CircularTree derives real-root membership
from the actual root index; it does not maintain an extra root-membership flag.
Initialization, first discoveries, changed-head edits, first hits and safe
unreachable removals execute these circular operations directly.

CircularPositionFrame proves equality of resumption states and charges under
the unchanged retained-prefix predicate. CircularBucketFields derives the
cleanup obligations from the actual old/new models and composes the circular
tree with computed residue buckets and late position clearing. CircularRawUpdate
adds the actual boundary-array tail routines. A reference state appears only
in proofs, not as a second runtime tree or a supplied correct output.

    initialization <= 4 (89 D_out(V) + 2 D_in(V) + 86 |V| + 108).
    update <= 4 (97 D_out,new + 12 D_in,new + 16 D_out,old + 251 s + 222).

These are selected indexed-field/control counts for the same execution that
preserves the complete model, certificate-size bound and exact deletion
stream. The factor four bounds the circular operations by the reference
charges. It is not a measured slowdown or speedup. Allocation, reclamation,
expected dictionary cost and closure-evaluation time are not included.
The active-update theorem still has registered-endpoint, reachable-tail,
old-state and graph/adjacency hypotheses; inert dispatch and registration
are not inferred from this result.

All 1976 declarations passed fresh source compilation, dependency auditing
and bundled kernel replay on Lean 4.33.1. The two comparison drivers rebuild
from source independently. Current reports are verification/lean_check.json,
verification/lean_reference.json and verification/lean_stored.json. The full
paper goal remains active; NEXT_PROOF_OBLIGATIONS.md lists the remaining work.

## Classical component concatenation and transposability

ClassicalLabels defines classical search by complete vertex coverage and
maximal chronological labels at each selection. RootedLabels proves its
connection to the existing recorded RootedOrder with root-firstness, distinct
vertices and exact reachable coverage. The definition of classical search
does not assume a component decomposition.

ComponentCut derives exhaustion of the entered component from a path crossing
the selected/unselected cut: a remaining reachable vertex with a selected
predecessor dominates the empty label of an outside vertex. Symmetric adjacency
then makes the remaining vertex set closed. ComponentOrders proves both
directions of component concatenation for any finite distinct closed vertex
list, including the empty graph. Each block is a complete RootedOrder of its
own component. reorder_components proves validity after any permutation of
the component blocks. These are mathematical search theorems; they do not
prove the dynamic component registry or its split/merge cost.

TranspositionValidity is now also in the primary registration. It proves the
exact four-vertex graph and complete rooted witness executions, failure of
transitivity/equivalence, and impossibility of representing exchangeable pairs
by one cell identifier per vertex. The registration adds 21 new component/
label declarations and the eight previously separately checked transposition
declarations. All preceding 1504 algorithm proof sources are unchanged.

## Label classes and stored slice formulas

EqualLabels connects equality of chronological adjacency bits to both strict
comparisons being false. LabelClasses proves that every radix cell is exactly
one equality class and that the complete cell list is strictly decreasing.
Both properties are transported through history equivalence to the actual
stored fringe, and recorded_classes instantiates them after every nonempty
valid prefix. The initial root split is a stipulated tie break; the
label-class assertion starts after root selection, as the manuscript now
states explicitly.

SelectionSlices defines a slice by reachability, being unselected and equal
labels. It proves the actual selection-cell identity, root maximum,
laminarity under ordered prefixes and distinctness of successive slices.
RecordedSubtree and PopSlice preserve the selected cell through later
recording as the actual pop branch or singleton leaf. SliceProjection ties
that occurrence to a node in the completed stored certificate, proves the
root/singleton/pop-rest formulas, and obtains the corresponding reachable
interval from CertificateIntervals. Theorems are general, not finite cases.

The distinctness proof corrects the manuscript's claim that two selected
vertices can have equal slices: the earlier selected vertex separates them.
The projection description therefore bypasses unmarked equal-interval nodes
without merging marked slices. The computed inclusion-tree construction and its combined linear structural
charge are checked by ProjectionProgram/ProjectionCost below. The quadratic
star member-enumeration remark is checked by StarCount and StarEnumeration. Exhaustive
computed marking is checked by SliceMarkProgram.
These 48 declarations change mathematical coverage only. The executed update,
adapters, production Python, raw timing records and tables are unchanged.

## Computed slice marking and interval annotation

PopValidity derives the selected-left-leaf invariant from the actual recorded
execution and transports it through history equivalence. SelectedStamps and
SliceMarks identify the complete marker sequence with the selected order.
NoPopEvent derives absence of the corresponding pop event for singleton
selections; it is not a supplied representation contract. SliceMarkCorrect
then proves that every emitted nonroot marker has exactly its selection-time
slice and timestamp. SliceMarkRoot handles the first selection by replacing
the first marker with the whole certificate in constant structural work.

SliceMarkProgram.collect uses an accumulator and never concatenates output
lists. Its program includes root correction. The same program has complete,
unique output in selected order, the slice meaning of every emitted marker,
and bounds on node inspections and marker/list-cons construction pairs.
Each count is at most Size.nodes stored + 1; SliceMarkBound derives
2 * (V.length + Size.arcs E V) + 4 from the actual recorded certificate.
Exactly order.length + 1 construction pairs are counted, including the first
marker replaced during root correction. These are structural operation
counts, not Python allocations, instructions or elapsed time.

SpanAnnotation supplies a separate numerical annotation pass. It carries the
next selected-leaf position from the left child to the right child, stores
the original source node, and constructs successive half-open boundaries.
Decorates proves this correspondence recursively; annotate_interval identifies
the root boundaries with the selected projection's length. annotate_visits
counts exactly one inspection and annotated node per certificate node.
No selected-leaf list or repeated subtree scan occurs in the procedure.
ProjectionProgram connects these annotations to a computed ordered inclusion
tree; ProjectionCorrect proves its slice meaning and child links, and
ProjectionCost charges the combined computation below.

The 53 new declarations do not change the executed update, adapters,
production Python, benchmark records or tables. The existing comparison
campaigns regress the unchanged maintainer; they do not independently execute
the new marker or annotation procedures. Their evidence is the Lean proofs.

## Computed ordered slice-tree projection

ProjectionProgram.run annotates the input certificate, reconstructs an ordered
forest with an accumulator, and erases the temporary event fields. Its output
payloads contain only vertices; the other fields are interval endpoints,
children and siblings. Neither output enumeration nor the set-based meanings
are called by this program. RootForm derives the root case from actual replay.
PopValidity supplies the actual selected-left-leaf fact established earlier.

ProjectionCorrect proves complete vertex order, one node per selected vertex,
the root interval and every node's graph-slice meaning. ForestRange and
ForestIntervals prove that endpoints extract exactly that node's contents
from the selected order, and that children are ordered by their lower
endpoints. ForestStructure proves containment iff ancestry, proper containment
iff strict ancestry, and direct child iff nearest proper containment; these
properties follow from the output's established unique vertex order rather
than a supplied desired inclusion-tree contract.

ProjectionCost.recorded_projection bundles graph-slice meaning, root shape,
ordered children and nearest-inclusion links with the charge of that same
computed output. Charge counts annotation visits/constructions, collection
visits, selected-node constructions, erasure visits and erased-node
constructions, plus one fixed final step. The annotation unit combines its
inspection and its one annotated-node construction. The bounds are
6 * Size.nodes stored + 2, at most 8 * Size.nodes stored, and
12 * (V.length + Size.arcs E V) + 20. These are normalized structural units:
each covers a constant number of fixed-field operations under the paper's
word-RAM representation. They are not field-level Python counts or latency.

Endpoints are zero-based half-open [lower,upper), representing the paper's
one-based inclusive interval [lower+1,upper]. All emitted slices are nonempty.
Temporary marks retain event pointers only during construction; the final
GenericForest.Forest vertex output has no event/time/source fields.

LeafConvention implements the paper's conventional first-vertex-leaf
conversion. Its output restores exactly to the labelled forest and has the
same vertex order; it creates exactly two nodes per input slice and has
visits plus constructions equal to 4 * input-node-count + 1.

The 96 new declarations do not change the executed maintainer, comparison
adapters, Python, manuscript, benchmark records or timing tables. Existing
comparisons regress the unchanged maintainer; they do not execute this new
projection. Its evidence is the Lean proofs. The later StarGraph/StarCount/
StarEnumeration packet completes the rooted-star member-enumeration remark;
see the following proof inventory.

## Concrete slice-tree separation

SeparationGraphs defines exactly the two four-vertex digraphs in prop:sep,
using 0,1,2,3 for r,a,b,c, and deletes the same arc 0->2 with Dynamic.update.
built_rooted derives complete rooted execution from the actual computed
continuation. Before deletion both computed orders are [0,1,2,3]; the two
ProjectionProgram outputs are equal by computation. actual_slice_projections
instantiates the projection's graph-slice representation theorem for both
actual certificates, so this equality is equality of the paper's slice
summaries. The certificates are not history-equivalent (11 versus 9 nodes),
and the first alone contains the hit-all event (1,2).

After deletion, vertex 2 is reachable at shortest distance 2 in the first
graph, having had shortest distance 1, and is unreachable in the second.
The walk witnesses and universal lower bounds prove shortestness, rather
than supplying a free level function. updated_orders_iff proves that the
first graph's complete valid orders are exactly [0,1,3,2] and [0,3,1,2].
all_post_orders_differ quantifies over every complete valid post-update
order, and separation_witness bundles the identical old summaries and
different required outcomes for the actual deletion.

summary_only_impossible excludes one function of only the cached order and
slice tree from returning correct orders on both graphs for this fixed edit.
The graph is excluded from that function's input; this is a storage
separation, not a graph-access or representation-independent time lower bound.

The 26 new declarations do not change the maintainer, runtime adapters,
Python, manuscript or benchmark tables. Comparison campaigns regress the
unchanged maintainer; they do not directly execute these new graph definitions.
The witnesses and their meanings are established by the Lean proofs.

## Rooted-star member enumeration

StarGraph defines the actual directed star on List.range n rooted at 0.
For every n>0, rooted proves its complete ascending execution, slice
identifies every selection-time slice with the remaining suffix, and
actual_projection instantiates ProjectionCost for its computed certificate.
node_contents proves each emitted member list equals that ordered suffix.

StarCount.member_sizes derives sizes n,n-1,...,1. output_div gives exactly
n(n+1)/2 total member occurrences. recorded_member_bound gives the general
n^2 output-size cap on n registered vertices. These count actual output;
they do not cost evaluation of family/contents specification functions.

StarEnumeration.program copies every suffix. actual_program proves the
output equals the computed projection's materialized member lists.
enumeration_correct_cost proves n(n+1)/2 member constructions and charge
n^2+4n+1, between n^2 and 6n^2 for n>0. The charge counts case visits and
member/outer-list constructions. It is a structural word-RAM count, not
CPython allocation time, latency or the main update's expected-time bound.

The 40 new declarations do not change the maintainer, Python, adapters,
manuscript, benchmarks or timing tables. Existing comparisons regress the
unchanged maintainer; they do not execute these new procedures. Evidence
for these results is the Lean proof/kernel check. prop:proj is covered;
the later StarTree/StarWalk/StarWalkCost packet checks the actual-star
un-memoized parent-walk claim in lem:fringe; see the following inventory.

## Actual-star independent and memoized walks

StarTree derives the actual recorded certificate for the directed star on
n>=2 vertices: root isolation, the hit-all root event, and the remaining
pop chain, including the singleton case. It proves 2n+1 certificate nodes
and exactly n-2 events after cut T=1. A desired tree is not supplied.

StarWalk.plain is an independent recursive parent walk with no inter-call
memo. Its parent and birth fields are CertificateIndex.forest's fields of
the actual computed certificate. actual_profile derives every visit count
from actual node membership. all_sizes_start_vertices proves that the
selected done-node payloads are exactly the computed order after its root.

StarWalkCost.independent executes plain afresh for each selected handle.
all_sizes_exact proves n(n-1)/2+n-2 visits; all_sizes_bounds proves between
n^2/4 and n^2. same_ancestor_answers proves exact answer equality with the
memoized batch on those same handles. all_sizes_memoized_linear proves at
most 3n-5 memoized visits, instantiating the actual n-2 later events.

These 51 declarations check the star-walk remark in lem:fringe. The units
are parent-walk visits, with fixed field/control work per visit; they do not
count construction of the specification forest/enumeration as an efficient
preprocessing procedure, CPython allocation/latency, physical storage, or
the main expected-time bound. Maintained reconstruction has its separate
already-checked preparation and walk procedures. The existing comparison
campaigns do not execute these new star procedures. Python, adapters,
manuscript, benchmark code and timing tables are unchanged.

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

## Paper-to-proof map

Each row describes the named result; later composition rows extend the
scopes of earlier stages.

| Result | Main checked statements | Scope |
|---|---|---|
| Concrete storage separation | SeparationGraphs.actual_slice_projections, separation_witness, updated_orders_iff, all_post_orders_differ, summary_only_impossible | Exact manuscript graphs and computed old histories; equal true slice summaries, different pivot records, applicable arc deletion, shortest-distance change 1 to 2 versus unreachability, and all valid updated orders. The summary-only impossibility excludes graph input and is not a time lower bound. |
| Actual star parent walks | StarTree.certificate_formula, certificate_later_events; StarWalk.actual_profile, all_sizes_start_vertices; StarWalkCost.all_sizes_exact, all_sizes_bounds, same_ancestor_answers, all_sizes_memoized_linear | Actual computed certificate and post-root vertex starts; independent visits n(n-1)/2+n-2 for n>=2, with quadratic lower/upper bounds, and the same ancestor answers as a memoized batch with <=3n-5 visits. Walk-visit units; not preprocessing, physical memory or expected runtime. |
| Computed ordered projection | ProjectionCost.recorded_projection, recorded_correct_cost, charge_linear; ProjectionCorrect.stored_interval, stored_nearest_inclusion; LeafConvention.program_restore, conversion_charge | Actual computed ordered slice-tree projection with graph-slice meaning, implicit intervals, root correction, nearest proper-inclusion child links, event-field erasure and combined linear structural charge. Conventional leaf conversion is also checked. The quadratic star member-enumeration remark is checked by StarCount and StarEnumeration. |
| Computed slice marking and annotation | SliceMarkProgram.program_order, program_selected, program_counts; SliceMarkBound.graph_counts, emitted_exact; SpanAnnotation.annotate_correct, annotate_interval, annotate_visits | Exhaustive root/singleton/pop marking with linear structural counts; recursive numerical annotation with exact node visits. Computed ordered projection and combined structural cost are checked in the following row; the quadratic star remark is checked by StarCount and StarEnumeration. |
| Label classes and slice semantics | LabelClasses.recorded_classes; SelectionSlices.recorded_selection, slices_laminar, ordered_slices_distinct; SliceProjection.root_projection, recorded_node, node_formula, recorded_interval | Exact ordered classes after root selection; reachable selection slices, root maximum, laminarity and distinctness; actual indexed stored pop/singleton nodes and intervals. The computed construction and combined structural charge are checked by ProjectionCost; the quadratic star remark is checked by StarCount and StarEnumeration. |
| Undirected component concatenation | ClassicalLabels.ClassicalOrder; RootedLabels.rooted_iff_labels; ComponentOrders.component_concatenation, reorder_components | Independently defined label-maximal search iff complete rooted component blocks, for finite distinct closed symmetric graphs, with empty graph and arbitrary component order included. Dynamic component maintenance/cost is separate. |
| Transposability is not an equivalence | TranspositionValidity.rooted_witness, not_transitive, not_equivalence, no_classification | Exact four-vertex graph, complete rooted replay with reachable coverage, all three exchanges, and no possible cell-identifier classification. |
| Replay/four points | Order.label_valid_iff_four_point; Partition.front_replay_iff_four_point; Reachability.rooted_replay_iff_four_point | Includes root and exact-reach hypotheses. |
| Complete computed functional update | CellUpdate.update_eq, update_correct; VerifiedUpdate.update_correct; Completion.finish_correct | Computes its suffix, termination and coverage; registered reachable-tail case. |
| Boundary and history | MemberLists insertion/deletion_list_correct; Dynamic.corrected_step; CellBoundary.compile_correct; Completion.stored_history_correct | All four edits, singleton/empty sides and history equality up to leaf-member permutation. |
| Actual BFS distances and parents | ActualDistances.rooted_distances, distance_monotone, level_block, parent_distance | Constructs shortest distances on reachable output; no supplied distance certificate and no assumption that the registered residue is reachable. |
| Retained/first-hit parent values | ParentState.seed_correct, parent_map_correct, computed_parents_bfs | Includes vertices with no old parent. The later Aux and Children layers maintain actual fields and links; level boundaries remain separate. |
| Certificate intervals | CertificateIntervals.stored_node_intervals, stored_reachable_projection | Every actual indexed subtree has a selected-order interval and an extended-order interval; selected leaves are exactly its reachable vertices. Slice projection remains separate. |
| Size and event charge | Size.certificate_size_bound; EventCharge.suffix_event_charge | Concrete recordings, exact node bound and affected-set event charge. |
| Stored-access fringe stage | CertificateIndex.certificate_walk_bound; FringeProgram.recorded_correct_cost; CellUpdate.reconstructed_correct_cost | Derived certificate/input invariants, exact ordered cells and normalized charge <=16s+8e. Maintained-store construction is not costed. |
| Indexed list and cell operations | IndexedLinks.move_correct_cost, initialize_correct_cost; IndexedCells.move_correct_cost, erase_correct_cost, insert_correct_cost | Shared member heap and maintained ownership. Local movement/deletion/insertion preserve the representation. |
| Indexed neighbor refinement | NeighborOrder.refine_correct_cost; NeighborSweep.loop_correct_cost; IndexedRefinement.computed_split_correct_cost | Computed groups, maintained owners/member/outer lists, ordered refinement up to member permutation, selected charge <=40d. Physical allocation/reclamation, certificate recording and full-update composition excluded. |
| Indexed continuation and update connection | IndexedResume.complete_prefix_correct_cost; IndexedUpdate.update_correct_cost; PrefixVisited.prefix_seen | Computed corrected cells and old position view feed seeding, selection, stopping and neighbor refinement. Correct suffix and selected charge <=40D_out+2D_in+41s+6 for the same program. Corrected-cell preparation, certificate mutation and auxiliary stores are outside this charge. |
| Persistent certificate edits and footprint | CertificateRecord.fork_correct_cost; CertificatePop.pop_correct_cost; CertificateHit.split_correct_cost; CertificateFootprint.recorded_storage_bound | Concrete node stores, joined local partition/certificate edits, exact footprint and recorded-node count. |
| Complete stored-certificate continuation | CertificateSweep.refine_correct_cost; StoredFinish.complete_prefix_correct_cost, recorded_event_charge | Actual mapped recording, complete valid suffix, stored history equivalent to fresh replay, stored-node/event bounds and charge <=50D_out+2D_in+40s+6. Requires a valid boundary state; its efficient construction and auxiliary stores remain. |
| Maintained vertex-leaf lookup | CertificateLeafMap.locate_correct_cost; LeafCompletion.finish_correct_cost; LeafInput.prepare_correct_cost | Exact live/residue/completed lookup, preserved through the complete recorded continuation with charge <=50D_out+2D_in+45s+6. Actual handle preparation costs 5s. Boundary-state construction remains. |
| Ordered fringe on persistent fields | StoredCut.stored_cut_targets; StoredFringeProgram.recorded_correct_cost | Actual maintained leaf/parent fields produce exact cut-root handles and ordered cells, with <=21s+8e including handle preparation. StoredUpdate consumes them, and OrderUpdate now constructs the required suffix/residue input. |
| Subtree clearing and collapse | CertificateReclaim.clear_correct_cost, depth_bound; CertificateCollapse.collapse_correct_cost, collapse_rep_frame; StoredCutForest.roots_mass | Exact node/index deletion with outside frame, <=4q per subtree, root-preserving collapse <=4q+4, disjoint cut-forest mass <=c+2e. Now composed into cut restoration; physical allocator costs remain. |
| Joint stored cut restoration | CutRebuild.execute_correct; CutPartition.rebuild_linear; StoredCutRestore.restore_correct_cost | Earlier restoration variant produces the exact cut history and valid joint state with charge <=51s+16e+6. Physical reset/disposal of its fresh logical partition is excluded. StoredUpdate uses actual draining and pending cut preparation instead. |
| Cut restoration reusing indexed stores | IndexedDrain.drain_correct_cost; IndexedDrainBound.drain_input; NamedSeed.append_correct_cost; StoredCutReuse.restore_correct_cost, stored_projection | Actual draining, slot/member rows and named seeding reuse the linked stores with exact cut semantics and charge <=69s+16e+8. StoredUpdate reuses these components while postponing seeding until after correction. Physical allocation/recycling/space remain separate. |
| Computed stored boundary correction | BoundaryClassified.recorded_cut_classified; BoundaryLocate.locate_correct_cost; BoundaryProgram.recorded_repair_correct_cost | Actual held-row search, indexed leaf/parent discovery and local node/list edit, with exact whole-history correction and charge <=13s+71. Input-side classification is derived from replay. Its local replacement rows now feed the composed row splice and seeding stages below. |
| Stored cut/correct/resume composition | BoundaryAssemble.assemble_correct_cost; BoundarySeed.rebuild_correct_cost; CutPending.prepare_correct_cost; StoredBoundary.correct_cost; StoredUpdate.update_correct_cost; StoredUpdateBound.core_affected_charge | The computed cut, local correction, ordered row splice, named seeding and complete stored continuation are one program. Correct order/history/indices/node bound and selected charge <=50 D_out,new+2 D_in,new+16 D_out,old+151s+102 are proved. This inner stage receives input/positions; OrderUpdate below constructs and maintains them. |
| Initial stored search and executable interface | InitialState.create_correct_cost; InitialSearch.start_peek, search_correct_cost; StoredExecutable.update_eq, search_supported | Computed root isolation, linked seeding and stored search give a valid initial order/history store and charge <=50D_out+2D_in+61n+75. The executable update interface is exactly equal to StoredUpdate; no runtime ghost shape is needed. |
| Maintained selected order and input | GlobalOrder.create_correct_cost, suffix_correct_cost, replace_correct_cost; PartitionIdentity.leaf_fringe; StoredEnumeration.build_correct_cost; OrderCore.create_correct_cost; OrderUpdate.update_correct_cost | Actual order links, vertex positions and cached size are constructed and preserved. The same update constructs its input and has charge <=50 D_out,new+2 D_in,new+16 D_out,old+170s+123. RankUpdate adds the inverse-rank fields below; auxiliary/graph/cache state remains separate. |
| Both direct order indices | RankStore.replace_correct_cost; RankIndex.lookup_iff; RankCore.create_correct_cost; RankUpdate.update_correct_cost | Actual inverse-rank writes/clearing and coherent bidirectional indexing are composed with the same update; selected charge <=50D_out,new+2D_in,new+16D_out,old+174s+129. Auxiliary/graph/cache, physical and expected costs remain separate. |
| Retained prefix parents and levels | PrefixLevels.update_prefix_parents, update_prefix_levels; RankPrefix.update_retains_prefix | Derives unchanged first parents and actual shortest distances on the retained prefix, including for the computed update. |
| Indexed parent selection | PositionMinimum.scan_correct; FirstMinimum.scan_eq_find_rank; IndexedParent.correct_cost, bfs_parent | Incoming-neighbor and index procedure equals first-hit semantics, with charge <=4d+3 and the BFS parent-distance relation. AuxRun now invokes it inside AuxUpdate; ChildrenUpdate composes child links around that execution. Level boundaries remain separate. |
| Stored parents and levels in the update | AuxFields.clear_suffix; AuxStep.advance_correct_cost; AuxRun.run_correct_cost; AuxCore.create_correct_cost; AuxUpdate.update_correct_cost | Actual initialization, suffix clearing and ordered field writes preserve first parents, shortest levels and absent residue values in the same executed core, with selected update charge <=50D_out,new+6D_in,new+16D_out,old+189s+134. ChildrenUpdate composes child links around this execution; level-boundary, graph/cache, physical and expected costs remain separate. |
| Stored child lists in the update | ChildrenEdit.detach_correct_cost, attach_correct_cost; ChildrenRun.detach_correct_cost, attach_correct_cost; ChildrenBridge.parent_before, last_childless, retained_parents; ChildrenCore.create_correct_cost; ChildrenUpdate.update_correct_cost | Actual shared child-link heap, explicit sentinel initialization, reverse detachment and forward attachment are composed with parent/level updates. Same-execution selected bound <=50D_out,new+6D_in,new+16D_out,old+205s+139. Level boundaries and representation/dispatch obligations remain. |
| Indexed level boundaries in the update | LevelStore.trim_model; LevelRun.fill_correct_cost; LevelCore.create_correct_cost; LevelUpdate.update_correct_cost; LevelShape.dense_endpoints; LevelEndpointSpec.stored_endpoint | Actual indexed endpoints and height are initialized and replaced using old/new suffixes. Last-position and dense-level meaning are derived from stored shortest distances; same-execution selected update charge <=50D_out,new+6D_in,new+16D_out,old+215s+150. Graph/dispatch, physical and expected costs remain separate. |
| Actual boundary array in the update | BoundaryPrefix.trim_prefix; BoundaryAdvance.step_correct_cost; BoundaryResume.run_correct_cost; RawLevelCore.create_correct_cost; RawLevelUpdate.update_correct_cost | Python's omitted-final-endpoint convention, indexed end popping, root fallback and suffix stitching are in the executed functional pipeline, with selected update charge <=50D_out,new+6D_in,new+16D_out,old+226s+162. VirtualRawUpdate below replaces the earlier field/child reconstruction; physical representation and expected runtime remain open. |
| Selective parent/level update | HeadProgram.correct_cost; FirstHitRow.correct_cost; FirstHitResume.correct_cost; SelectiveFields.correct_cost; SelectiveUpdate.update_correct_cost; SelectiveRawUpdate.update_correct_cost | Actual old-state head correction, outgoing first hits, same-parent levels, unreachable cleanup and complete stored update composition with joint correctness/selected charge. This earlier field program is refined by VirtualRawUpdate below; expected physical time remains open. |
| Concrete virtual-root tree and composed update | VirtualTreeInit.create_correct_cost; VirtualFreshLeaf.empty_children; VirtualCleanupInput.invariant; VirtualSelectiveFields.correct_cost; VirtualLevelCore.create_correct_cost; VirtualRawUpdate.update_correct_cost | Raw pointers, presence, real-root index, arbitrary sibling order, cleared removed links, first discoveries and derived leaf-safe cleanup are in the same executed update, with complete new-state correctness, stored certificate-size bound and selected charge. BucketRawUpdate below replaces reverse-list cleanup with a computed equivalent bucket stream. CircularRawUpdate below supplies indexed circular lists. Dispatch/registration, allocation and expected runtime remain open. |
| Computed bucket cleanup and shared index | CleanupBucketInput.order_correct_cost; CleanupPositionFrame.shared_bucket_reads; DeferredPrefix.reference_flag; VirtualPositionFrame.complete_eq; BucketTail.reference_eq_cost, safe; BucketFields.reference_correct_cost; BucketUpdate.update_correct_cost; BucketRawUpdate.update_correct_cost | Actual residue enumeration, deferred position writes, bounded bucket construction, safe descending deletion and position clearing compose with whole-update correctness and selected charge <=97D_out,new+12D_in,new+16D_out,old+251s+222. Physical representation and expectation remain open. |
| Indexed circular tree and composed update | CircularRelation; CircularTree.root_edge_eq; CircularLevelCore.create_correct_cost; CircularPositionFrame.complete_eq; CircularBucketFields.refines; CircularRawUpdate.update_correct_cost | Optional heads, node indices, payloads, lengths and cleared null links refine the reference ordered rows. Initialization and the same non-inert update preserve the complete state and node-size bound, with identical deletion stream and selected charge at most four times the preceding reference bounds. Allocation/recycling, dispatch/registration and expectation remain open. |
| Directed instability | Instability.general_instability, sparse_family, single_arc | All n>=5, all valid order pairs, both directions. |
| In-place writes | Writes.instability_writes, reverse_instability_writes | Every direct-entry write trace under the stated single-materialization interface. |

All names have the DynamicLexBFS. prefix. FULL_VERIFICATION_GOAL.md retains
the unproved parts of the other manuscript claims; this table is not an
assertion that omitted claims are proved.

## Implementation comparisons and counters

The differential suite decodes actual stored Python certificates and
tests 94,184 updates from all 7,892 valid root-first orders on all 4,164
loopless graphs at n=2..4. It checks actual Python maintenance for its
chosen order and independently validates Lean's computed order, reachable
set, fresh certificate and parents. Tie choices may differ.

For all 45,156 non-inert cases it additionally executes CellUpdate and
compares its complete order, exact unsorted Lean history and parent values
on every registered vertex with VerifiedUpdate. Inert cases do not run
CellUpdate and are excluded from this count. These finite comparisons do
not constitute a Python execution/refinement proof.

The adapter additionally executes IndexedUpdate on all 45,156 non-inert
cases, using the actual decoded old certificate, old suffix and Python
position map, with updated adjacency lists. It independently checks prefix
preservation, legal replay, exact reachability, uniqueness, final owner
presence and the seeding/continuation charge. This executes the indexed
instruction programs. Tie choices may differ from both earlier Lean and
Python orders. It does not prove Python heap refinement or mutable
certificate correctness; its metadata/adjacency adapters use scans outside
the measured stage.

The additional StoredMain campaign passed 4,237 actual initial searches and
23,892 stored updates. It covers all 4,165 loopless directed graphs at
n=1..4 with one computed old order per graph, plus 64 reproducible seeded
graphs at n=5..8 and eight path/shortcut/star/disconnected cases. Every
eligible non-inert arc toggle is checked. This is distinct from the older
all-valid-order campaign. All four boundary cases occur, including 5,650
updates whose head was in the old residue.

The campaign additionally checks literal Python bfs_level values after all
4,237 initializations and 23,892 updates, including the cases where the
implementations choose different valid vertex orders. Every serialized array
slot and the cached count are checked, including absent slots.

The old store is constructed by CircularLevelCore.create. CircularRawUpdate then runs
the proved maintained-order update on it, including position lookup, actual
suffix/residue enumeration and global suffix replacement. The test reads
actual node records, cell contents, both leaf maps, owners, ordered fringe,
visited flags, order links, positions, inverse ranks, parent/level fields,
child links in both directions, raw boundary arrays and size counters, comparing them with
independent replay, queue-BFS distances, reachability and the Python maintainer. Tie orders may
differ. All selected charges passed their explicit bound; the largest
charge/bound ratio was 0.190206. These are Lean selected primitive charges,
not measured Python operations or runtime. Campaign selection, adjacency
input construction and serialization remain test scaffolding.
This finite campaign is not a formal Python refinement proof or a proof of
asymptotic complexity; the latter stage charge is established by the general
Lean theorem. The fresh report is verification/lean_stored.json.

The circular-tree campaign checks raw parents, presence, derived real-root
membership, optional heads, both link directions, node payloads, lengths,
vertex indices and cleared inactive links. It independently inspects Python's
circular lists and indices after every initialization and update. The adapter
receives and reports the outgoing/incoming enumeration actually used by Python;
the driver checks these rows before comparing the trees. Supplying numeric
neighbor order instead can legitimately change sibling order.

For 18,005 updates with the same selected order, the parent/level fields and
exact sibling order agree across languages. The other 5,887 valid tie orders
are checked independently, without claiming equality of their trees. All
23,195 preexisting Python node handles removed during the campaign had both
links cleared. These observations do not prove object-lifetime or interpreter
refinement. The new charge ratio uses the circular program and its factor-four
bound; it is not a runtime improvement over the preceding reference ratio.

All 23,892 updates also compare the computed Lean bucket stream with actual
Python Tree.remove_node calls, covering 8,308 deleted vertices. The functional
stream equality and safe deletion are proved in Lean; Python agreement here
is finite differential evidence.

The original untimed fringe trace covers 48,040 benchmark updates and
21,704 calls through n=2000. It observes original lex_cert.fringe_at using
sys.settrace, with explicit selected-operation sites. The Python envelope
is visits <= s+2e and selected primitives <=12s+10e. Allocation is reported
separately and excluded from the numerator. No latency is measured.

    python bfs/check_fringe_scale.py --output fringe_scale
    python bfs/analyze_fringe_scale.py fringe_scale
    python bfs/check_fringe_adversarial.py --output fringe_adversarial

The ratio table divides those Python counts by the separate Lean normalized
16s+8e charge. Global min/median/max remain 0.375000 / 0.663434 / 0.791361.
The units differ; these ratios do not establish tightness of Lean constants.
The separate n=2000 campaign has 400 relabelled calls and 40 baseline
reproductions. All profiles match the identity input, supporting label
robustness on one graph family without adding new graph structures.

Production Python sources, original timing records and runtime table bodies
are unchanged by this proof extension. Independent human statement review
and a public artifact pin remain separate publication actions. No independent
human endorsement or externally reproduced kernel run is claimed.

The complete supplied-certificate checker is CandidateCertificate, with
map domains derived by CandidateRest and a promised-size linear selected
bound in CandidateBounds. It extends VerifierSuite; see PRIMITIVE_MODEL.md.
The full mathematical verification goal is still active.
