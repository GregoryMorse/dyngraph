# Primitive charges and their place in the pipeline

VerifiedUpdate.update is the original scanning reference. It calls
History.cut, Dynamic.amend, Completion.finish, History.run and
ParentState.scan/seed, and does not call FringeProgram.reconstruct.

CellUpdate.update is the new composed functional program. It calls
FringeProgram.reconstruct, passes those cells to CellBoundary.run, and
continues with CellCompletion.finish. CellUpdate.update_eq proves equality
of the complete state with VerifiedUpdate.update; update_correct transfers
all correctness conclusions to this SAME composed definition. This is an
actual dependency, not merely two procedures imported into All.

The boundary program's instructions contain old event shape and empty-side
flags. CellBoundary.compile specifies them from the cut history, and its
proof includes empty sides and all four edits. This reference does not
efficiently construct or maintain that metadata. The later StoredBoundary
program below derives and executes the correction from maintained fields.

The composition is functional, not a whole-update cost theorem. It still
evaluates compile/attach specification scans, scans seen for reachability,
uses list-based cell refinement, and materializes history and parent maps
through reference operations. Its runtime is not covered by 16s+8e.
NEXT_PROOF_OBLIGATIONS.md and FULL_VERIFICATION_GOAL.md distinguish these
remaining tasks from the now-proved functional composition.

## Stored cut/correct/resume core

StoredUpdate.update is now a single operational pipeline. It calls
StoredBoundary.correct, constructs the prefix seen view from the old position
map, and calls LeafCompletion.finish on the computed joint boundary. The
stored builder calls CutPending.prepare and BoundarySeed.rebuild. Thus the
checked node/list correction and the continuation are actual dependencies
of this update, with both correctness and charge about the same result.

CutPending executes stored fringe discovery, drains the existing linked
partition and performs node/index clearing while collecting the resulting
slot/member rows. It stops before seeding. BoundaryAssemble reads the old
affected slots, executes the computed local edit, and splices its replacement
rows into the held fringe. BoundarySeed then seeds the corrected rows into
the same drained stores. No discarded intermediate partition is built.

The splice tests at most two old slot identifiers for each row. A membership
test costs at most 5, row dropping at most 8c+1, and replacement at most
8c+r+1 for c old rows and r replacement rows; r<=2 is derived from the edited
event. Old slot reading costs at most 6. Context decomposition and outside
frames prove the resulting row order exactly; the context is not traversed
by the program. Old row positivity is supplied by the actual cut collection,
and new row positivity is preserved by the edit and splice.

| Actual stage | Selected charge |
|---|---|
| Corrected row assembly | <=21s+80 |
| Assembly and corrected partition seeding | <=34s+84 |
| Pending cut, including discovery/drain/clearing/row collection | <=56s+16e+6 |
| Whole corrected boundary | <=90s+16e+93 |
| Stored boundary and complete continuation | <=50 D_out,new+2 D_in,new+135s+16e+102 |
| Same update after old-event substitution | <=50 D_out,new+2 D_in,new+16 D_out,old+151s+102 |

Here U is the registered set outside the retained prefix, s=|U|, and e is the
old certificate's post-cut event count. StoredPrefix and the actual cut-member
identity derive the supplied enumeration's size as s. StoredUpdateBound
derives e<=s+D_out,old from the old recorded execution. D_out,old is the
registered-graph outgoing-degree sum on U. The new quantities are sums of
the actual supplied successor/predecessor list lengths on U; the theorem
does not replace arbitrary repeated predecessor entries by a simple-graph
degree. These coefficients use the declared primitive normalizations.

The theorem covers a registered updated head outside the retained prefix
and a reachable changed tail in the old order. It derives the active-head
condition from the recorded cut and registered membership. Its input is a
valid old store, old position index, suffix/residue enumeration and adjacency
lists for the changed graph. No target, corrected partition, valid new order
or total cost is assumed. Shape and context values are proof witnesses;
the stored forest reads actual heap fields.

This inner core receives its position index and input enumeration. OrderUpdate
below now constructs them from maintained stores and writes the global suffix.
VirtualRawUpdate further composes auxiliary parents/children/levels and the
global order. Graph/cache state, dispatch, physical storage lifecycle and
probabilistic dictionary costs remain. This is a selected primitive
bound for the stored algorithmic core, not the paper's full expected runtime,
the cost of evaluating Lean function-store closures, or a CPython proof.
The original differential adapter executes the earlier IndexedUpdate. The
additional StoredMain adapter executes this stored core through
OrderUpdate and StoredExecutable.update, which is definitionally equal to StoredUpdate.

## Maintained selected order and input construction

PositionStore traverses supplied suffixes to clear old positions and assign
consecutive new positions. replace_prefix_flag proves that these writes
preserve the retained-prefix membership view. GlobalOrder joins that index
to a separate doubly linked selected-order list and a cached length. Reading
the suffix starts at the retained pivot, and LinkedCut detaches it with two
field writes. Appending the new suffix overwrites its inactive link fields.
No prefix traversal or renumbering occurs. Inactive link fields are permitted
outside the represented list; physical store lifecycle is still separate.

PartitionIdentity proves uniqueness of represented linked lists and cell
contents. Ownership then strengthens cellwise permutation correspondence to
exact equality with the stored certificate's own fringe. PartitionRead
follows the actual outer/member links and uses charged appends to flatten
its computed rows. The traversal fuel comes from a stored size counter;
recorded_fuel derives its sufficiency from the recorded vertex set.

| Computed stage | Selected charge |
|---|---|
| Global order/index construction on k selected vertices | 8k+4 |
| Suffix read on q old suffix vertices | 3q+1 |
| Residue read on r live vertices | <=9r+5 |
| Complete suffix/residue input, s=q+r | <=9s+9 |
| Global replacement, old/new suffix sizes q,q' | 2q+8q'+8 |
| Initial search plus order/index/registered-size construction | <=50D_out+2D_in+70n+82 |
| Same update including input and global replacement | <=50 D_out,new+2 D_in,new+16 D_out,old+170s+123 |

OrderUpdate invokes StoredEnumeration, the proved stored cut/correct/resume
core and GlobalOrder.replace. Its theorem derives both suffix sizes <=s
from the recorded input and computed complete new order. It preserves the
same OrderCore.Model returned by initialization, including canonical replay,
global links/positions and the registered-size counter. The actual stored
certificate also retains its node-size bound. Neither a position function,
input list, correct new output nor target charge is supplied by a caller.

## Direct inverse-rank fields

RankStore adds the paper's rank-to-vertex interface as indexed fields. Its
program clears the old suffix by numeric indices, then writes the new suffix.
It does not traverse the prefix or find ranks by scanning the selected order.
The model specifies all ranks, including absent entries at zero and beyond
the selected order. RankIndex proves both indexing directions agree.

| Procedure | Selected charge |
|---|---|
| Write k consecutive rank entries | 2k |
| Clear k consecutive rank entries | 2k |
| Replace old/new rank suffixes of lengths q and p | 2q+2p+2 |
| RankCore.create, including the existing initial core | <=50D_out+2D_in+72n+84 |
| RankUpdate, including the existing maintained update | <=50D_out,new+2D_in,new+16D_out,old+174s+129 |

The loop units count a field write and counter/list advance. Replacement
adds two preparation units; the constructor/update wrappers add two/four
units for their additional field access and result construction. Both suffix
lengths are proved at most s. The correctness and total charge belong to the
same program, with no caller-supplied inverse-rank output or charge contract.

These remain abstract indexed-field semantics, not a physical flat-array
allocation or resizing proof. Graph adjacency mutation and rest/cache
bookkeeping remain obligations; VirtualRawUpdate supplies the BFS auxiliary
stores in the composed pipeline. Updated adjacency lists are
still supplied. Unit-cost function stores and selected charges do not prove
physical allocation/closure costs or expected hashing.

## Local indexed parent selector

PositionMinimum.scan reads the position of each incoming neighbor and keeps
the least present rank. Its selected charge is exactly four units per list
item for the indexed read and bounded option/minimum/advance handling.
IndexedParent.compute returns no parent for the root (charge one); otherwise
it scans and reads the resulting inverse rank, with three additional units.
correct_cost proves exact first-predecessor semantics and charge <=4d+3,
where d is the supplied incoming-list length. bfs_parent connects this same
result to actual shortest distances on a complete rooted order.

AuxStep now invokes this procedure in an actual parent/level field write.
It derives that the predecessor's level is already stored in the settled
prefix; it does not assume the desired new level. AuxRun executes these
steps along the new suffix. PrefixLevels/RankPrefix justify preserved prefix
fields, including after a changed head enters from the old residue.

| Additional procedure | Selected charge |
|---|---|
| Clear both auxiliary fields on q old suffix vertices | 3q |
| Compute and write one parent and level | <=4d+8 |
| Fill a computed suffix of q vertices | <=4D_in+9q |
| AuxCore.create, including the maintained initial core | <=50D_out+6D_in+81n+88 |
| AuxUpdate, including the maintained update | <=50D_out,new+6D_in,new+16D_out,old+189s+134 |

Clearing counts two field writes and one list advance. AuxStep adds five
normalized units to the selector for the level read/derivation and field/result
writes; the suffix loop adds one advance unit per vertex. Initialization adds
four units for empty-field and result construction. The update additionally
reads the old suffix through GlobalOrder (3q+1), clears its fields and adds
four wrapper units. Both suffix lengths and incoming-list mass are charged
to the affected set. The caller supplies neither new field values nor a
distance function; the latter is derived in the proof from the computed order.

This parent/level program is composed into ChildrenCore/ChildrenUpdate and
the later LevelCore/LevelUpdate endpoint layer below. Graph/cache/dispatch,
physical storage and expected hashing remain outside the current chain.

## Child-link initialization and suffix replacement

ChildrenLists uses a stable tagged vertex address for each parent sentinel
and each child member. Its all-parent representation relates the actual heap
to the selected order filtered by actual parent fields. Filtering occurs in
the specification; the executed edits read only the parent and local links.

| Additional procedure | Selected charge |
|---|---|
| Detach one vertex | <=5 |
| Attach one vertex | <=6 |
| Reverse-detach q old suffix vertices | <=6q |
| Forward-attach p new suffix vertices | <=7p |
| Initialize registered child sentinels | 3n+2 |
| ChildrenCore.create, including all earlier stores | <=50D_out+6D_in+91n+92 |
| ChildrenUpdate, including all earlier stages | <=50D_out,new+6D_in,new+16D_out,old+205s+139 |

Each edit reads the actual parent field (one unit). A vertex with a parent
executes unlink (four field instructions) or insertBefore (five instructions).
The suffix traversals add one advance unit per vertex. Sentinel seeding
executes two writes and one loop unit per registered vertex, plus two units
for empty heap/result construction. ChildrenCore adds two wrapper units.
ChildrenUpdate reads the old suffix (3q+1), detaches it before AuxUpdate
changes parent fields, then attaches its computed new suffix and adds four
wrapper units. Both suffix lengths are bounded by the registered remainder s.

Child-list correctness, frames, parent-before-child, the empty-child condition
at reverse detachment and retained-parent equality are proved from the state
and computed orders. They are not new caller contracts. Unused child member
links may retain stale values; every live list and every parent sentinel has
the specified links. These are selected indexed-field/control units, not
physical allocation, closure evaluation, CPython time or expected hashing.

## Indexed level-endpoint replacement

LevelStore has a natural-number endpoint array and a height counter. At a
present level k, the canonical endpoint is the number of selected vertices
whose level is at most k. LevelEndpointSpec derives that this is its actual
last position. LevelShape derives that present keys are precisely the levels
below the height, using parents/shortest paths rather than a supplied density
contract. Outside that range the endpoint fields are absent.

| Additional procedure | Selected charge |
|---|---|
| Clear endpoint keys of q old suffix vertices | 3q |
| Trim and restore the prefix's cut endpoint/height | 3q+5 |
| Fill endpoints along p computed suffix vertices | 4p |
| LevelCore.create, including all earlier stores | <=50D_out+6D_in+95n+94 |
| LevelUpdate, including all earlier stages | <=50D_out,new+6D_in,new+16D_out,old+215s+150 |

Clearing charges a stored level read, endpoint write and loop advance per
vertex. Repeated keys may be cleared more than once. Trimming adds the pivot
level read, endpoint and height writes, and two construction/control units.
Filling charges a level read, endpoint and height writes and one advance unit
per vertex. Initialization adds two empty-store/result units. The update also
reads the old suffix (3q+1) and adds five units for cut-index read and wrapping.
Both suffix lengths are bounded by the affected registered set's size.

This field-store procedure clears keys using old suffix vertices. The Python
maintainer pops boundary entries from its array's end. No instruction-level
Python correspondence is proved. The same-execution theorem is about the
declared indexed functional procedure and its exact canonical endpoints.
Field-store realization, allocation, integer/handle widths and expected
dictionary costs remain separate from these selected counts.

## Actual boundary-array replacement

The LevelStore model above includes the final level endpoint. Python's
bfs_level omits that endpoint (except for its unconditional initial [1]).
RawLevelCore/RawLevelUpdate now use BoundaryArray with this actual encoding,
not the full-endpoint store. Its slot 1 corresponds to Python array index 0;
slot 0 and slots beyond the count are absent in the logical store. Both
models and their proofs remain available.

| Additional procedure | Selected charge |
|---|---|
| One indexed boundary push or pop | 4 |
| Pop k end entries and normalize an empty result to [1] | <=8k+11 |
| Trim the old trace at a prefix followed by q vertices | <=8q+19 |
| Stitch p computed suffix vertices | <=13p |
| RawLevelCore.create, including all earlier stores | <=50D_out+6D_in+104n+102 |
| RawLevelUpdate, including all earlier stages | <=50D_out,new+6D_in,new+16D_out,old+226s+162 |

Push/pop use a charged RankStore slot operation (2) and two counter/wrapper
units. Each successful pop iteration adds four count/peek/comparison/control
units; termination costs at most four. Empty-result normalization costs at
most five, and trim adds two construction units. The trace proof derives
k<=q except at the root cut, where the initial boundary adds at most one.
A stitch step charges at most twelve for transition/duplicate checks and a
possible push; the traversal adds one unit per vertex. The initializer adds
the seeded root entry and four construction/control units. The composed
update adds four cut-index/result units. No retained boundary-prefix traversal
or full-array copy occurs in these definitions.

These are the declared selected primitive units, compatible up to constants
with the manuscript's representation model. They are not allocation counts,
CPython latencies or a proof of expected dictionary cost. The child/parent
stages in that older RawLevelUpdate rebuild suffix fields and links. The
SelectiveRawUpdate stage below replaces its field reconstruction;
VirtualRawUpdate additionally composes raw virtual-root and selective child
operations. Physical circular-list translation remains separate. Direct Python-array comparisons are finite execution evidence.

## Selective field program

Checkpoint 1166 executed SelectiveRawUpdate. The older
AuxUpdate/RawLevelUpdate reconstruction remains proved separately.

| Procedure | Selected charge |
|---|---|
| Insertion head fields | <=12 |
| Deletion head fields, scanning d incoming entries | <=10d+5 |
| Visited or repeated first-hit target | 4 |
| First eligible target with a retained prefix parent | 8 |
| First eligible target needing assignment, including same-parent level write | 16 |
| One outgoing row with d entries | <=17d |
| Resume p suffix vertices with outgoing volume D | <=17D+2p |
| Cleanup q supplied old vertices | <=4q |
| Head/resume/cleanup, with old suffix q and new suffix p | <=17D+10deg_in(y)+2p+6q+16 |
| SelectiveUpdate, through complete parent/level fields | <=67D_out,new+12D_in,new+16D_out,old+185s+150 |
| SelectiveChildrenUpdate, with canonical child links | <=67D_out,new+12D_in,new+16D_out,old+201s+155 |
| SelectiveRawUpdate, with actual boundary array | <=67D_out,new+12D_in,new+16D_out,old+222s+178 |

These are conservative budgets for selected indexed fields and control
blocks. A first-hit step charges its executed branch; the row adds one
advance per neighbor, and the suffix adds two mark/wrapper units per pop.
Cleanup reads a visited flag, then either advances or writes absent parent
and level fields. The composed field routine includes two units per old
suffix entry for reversing its traversal and four wrapper units. The head
edit and cut read occur before global-index replacement; the continuation
uses the new index. FirstHitCut proves the retained predicate is unchanged.

The graph-dependent conditions are instantiated: old parents are derived
from AuxCore.Model, deletion's candidate absence from the old first parent,
first-hit distances from the computed valid order, and absence after cleanup
from exact reachability and frame lemmas. The update consumes RankUpdate's
actual suffix and state. A new correct field map is not supplied as input.

Logical parent fields normalize a detached/dummy root pointer to none; this
normalization in this earlier program does not itself implement a virtual-root
heap. Its child wrapper rebuilds canonical suffix links. The concrete tree
program below supplies raw fields and selective mutations with arbitrary
sibling order. Selected field/control budgets do not include a
physical allocator or prove expected hash-table costs, nor do they measure
CPython latency. Those limitations apply beside every charge above.

## Concrete virtual-root tree program

VirtualLevelCore.create and BucketRawUpdate.update are the checked reference
for the circular program described below.
The selected units are indexed field reads/writes and explicitly charged
control blocks. An owner/member pair denotes an occurrence in one child list;
the list rows in representation predicates are specifications, not runtime
inputs. Point updates denote indexed writes, not claims about the time needed
to evaluate a chain of Lean function closures. Equality, dictionary and handle
representation costs require the separate machine model.

| Procedure | Selected charge |
|---|---|
| Unlink and clear an owned child occurrence | 6 |
| Append one fresh owned child occurrence | 5 |
| Transfer, in either specified append/remove order | 11 |
| Initialize one child sentinel | 2 |
| Root-only virtual tree | 9 |
| Concrete add/remove edge, including virtual-root bookkeeping | <=13 |
| Prepare a fresh, detached or previously attached target | <=17 |
| Reparent and assign level | <=36 |
| First-hit assignment with same-parent branch | <=38 |
| One full first-hit step | <=46 |
| One outgoing first-hit row of length d | <=47d |
| Leaf-safe unreachable erase | <=30 |
| Reverse cleanup over q old vertices | <=31q |
| Concrete head/resume/cleanup with old q, new p and outgoing volume D | <=47D+10deg_in(y)+2p+33q+50 |
| Static first-discovery row of length d | <=39d |
| Root initialization plus discovery over p computed vertices | <=39D+p+11 |
| VirtualLevelCore initialization on V | <=89D_out(V)+2D_in(V)+86|V|+108 |
| VirtualRawUpdate, including order/history and raw boundaries | <=97D_out,new+12D_in,new+16D_out,old+233s+207 |

The charge is computed by the same program whose output invariants are
proved. The global update bound includes input enumeration, head pre-step,
maintained indices, first hits, safe cleanup and boundary-array tail work.
The old and new graph models derive the local first-hit and leaf conditions;
they are not assertions of the desired output supplied to the procedure.

Neutral self links encode cleared occurrences. They are not a proof of Python
null fields, physical object reclamation, hash-table expectation or latency.
VirtualRawUpdate is the checked reverse-suffix reference. BucketRawUpdate
below executes the proved equivalent bucket stream over the shared position
index. Python stream equality is finite differential evidence.
Outgoing first discoveries initialize the abstract tree; the reference Python
interleaves them with certificate operations. Physical representation,
interleaving/dispatch, registration, allocation and expected-time composition
remain separate obligations.

## Shared-index bucket primitive charges

These procedures use the same selected indexed read/write and control-block
units as the concrete tree program above. The returned charge includes bucket
zero-filling, residue enumeration and position clearing. It does not establish
physical allocation cost or closure-evaluation time.

| Procedure | Selected charge |
|---|---|
| Fill optional-position buckets from m residue members | <=4m |
| Descending collection of q bucket positions | <=3q |
| Zero-fill, fill and collect | <=5q+4m+3 |
| Enumerate m members of the actual stored residue | <=9m+7 |
| Compute the unreachable deletion order from the shared index | <=18s+12 |
| DeferredRank versus the previous RankUpdate | Saves exactly 2q old-position-clear units |
| BucketFields versus reference selective fields | At most 18s+12 additional units |
| BucketUpdate including stored order/history and tree | <=97D_out,new+12D_in,new+16D_out,old+230s+198 |
| BucketRawUpdate including raw boundary tails | <=97D_out,new+12D_in,new+16D_out,old+251s+222 |

Here q is old suffix length, m is final residue size, and s is the affected
registered-set size; the update proofs derive q,m<=s. BucketTail charges the
actual filtered node removals and actual stale-position clearing. The analysis
may overbound them by q, but the procedure does not execute a second reverse
suffix pass. Deferred position writes and late clearing are proved equivalent
to the old clear-first final index; the old reference is used in proofs only.
First-hit resumption is invariant under the proved equal retained-prefix
predicate, so the efficient tree stage consumes the same shared index.

The earlier reference campaign had selected-count ratio at most 0.686598.
It describes these selected units, not wall time or allocation latency. The
Python tracer records node-deletion calls, not these Lean charge units.

## Indexed circular tree in the primary program

CircularLevelCore.create and CircularRawUpdate.update are the current StoredMain
entries. CircularProgram executes optional next/previous field operations;
CircularIndex additionally maintains heads, lengths, payloads, fresh logical
handles and exact owner/vertex indices. These accesses and explicit control
blocks have selected unit charges. Nulling removed links is included. Logical
handle creation does not prove allocator, reclamation or address-width costs.
The representation theorem preserves ordered row contents and derives the
real-root membership test from the actual root index.

The concrete head, first-hit and cleanup procedures invoke these edits.
CircularBucketFields derives their input invariants from the old model and
the computed resumed model; CircularRawUpdate includes the boundary tails.
Reference states occur only in the proof. No second reference tree, supplied
deletion order or full old-position snapshot is a runtime input.

| Procedure | Selected charge |
|---|---|
| CircularLevelCore.create | <=4(89D_out(V)+2D_in(V)+86|V|+108) |
| CircularBucketUpdate.update | <=4(97D_out,new+12D_in,new+16D_out,old+230s+198) |
| CircularRawUpdate.update | <=4(97D_out,new+12D_in,new+16D_out,old+251s+222) |

The factor-four comparison is proved along with refinement for the executed
procedures, not assumed as an input contract. The complete bounds include
the existing stored cut/correct/resume stages, maintained order and indices,
computed bucket preparation, tree edits and, in the last row, boundary work.
The degrees and affected-set size have the same meanings as above. The active
update still requires registered endpoints, reachable tail, a valid old model
and adjacency enumerations satisfying the graph interface.

Across the 23,892 finite stored updates, selected charge totals 14,380,696
against a summed bound of 128,594,164; maximum per-update ratio is 0.190206.
These are the Lean program's selected counts, not Python primitive counts,
allocation costs or latency. The factor-four denominator differs from the
earlier reference denominator, so the lower ratio is not a performance gain.
The driver separately compares actual Python deletion calls, adjacency row
enumeration and, when vertex orders agree, exact sibling order.

This closes the indexed circular-list composition obligation. Initial
discovery/certificate interleaving, full maintainer dispatch/registration,
allocation and storage lifecycle, and expected representation time remain
separate obligations. The function-store model does not price evaluation of
Lean closures or prove the shipped Python heap.

## Initial construction and stored search

InitialView creates one or three node records and explicit root/residue
rows, with charge at most 18. In the split case the fork is executed once;
both its resulting store and its returned charge are used. InitialState
computes the residue with the charged erase and feeds those rows into
actual BoundarySeed seeding, yielding the complete joint initial model and
exact Size.initial history with charge <=15n+25.

InitialSearch reads the actual indexed front. start_peek derives that it
selects the registered root; no desired front choice is supplied. It executes
the root advance and the same LeafCompletion continuation used by updates.
search_correct_cost proves complete rooted order, exact reachable coverage,
stored replay, both indices and stored-node size for that actual result.
The charge is <=50D_out+2D_in+61n+75 over all registered vertices. It includes
the explicit V.length traversal used to obtain the continuation fuel.

StoredExecutable replaces the runtime ghost-shape parameter with an
existential representation proof, used only to justify decreasing parent
walks. The executable forest fields read the stored heap. update_eq proves
definitional equality with the whole StoredUpdate result and charge.
search_supported derives that representation proof from the proved initial
search. This interface introduces no assumed correct store or assumed cost.

The test driver creates old stores by CircularLevelCore.create, then executes
CircularRawUpdate. Position construction, input enumeration and global replacement
are inside the proved program and charge. The adapter reads actual global
next/previous links, vertex positions, inverse ranks, parents, levels, child
links, raw boundary arrays and counts in addition to the earlier
node/cell/leaf/owner fields. Campaign selection, repeated reads for reporting
and serialization remain test scaffolding. Counters measure Lean's selected
primitives, not Python primitives or elapsed time.

## Indexed link and split instructions

IndexedLinks.Program contains return, read-field and write-field
instructions. IndexedLinks.run executes these on a shared next/previous
heap and counts one for each field read or write. bind adds the counts of
its actual component executions. The invariant describes the cyclic list
through a distinguished sentinel; represented member lists occur in proof
statements and are not traversed by the mutation programs.

| Program | Exact field instructions | Checked postcondition |
|---|---:|---|
| unlink | 4 | Two neighbor reads, two writes; removes the specified live member. |
| insertBefore | 5 | One predecessor read, four writes; inserts a fresh member. |
| moveBefore | 9 | Executes unlink and insertion on the same heap; preserves both disjoint lists. |
| initList | 2 | Two sentinel writes; represents the empty list. |
| IndexedSplit.transfer on k hits | 9k | Executes k moves; derives the residual source and destination visit order. |

The local batch theorem assumes a distinct hit enumeration for a cell and
proves the resulting hit/miss partition up to within-cell permutation.
It does not assume the new heap invariant or the operation count.
NeighborGroups now derives this enumeration from adjacency and the owner
index. IndexedCells joins owner writes to the member-list edits, and
IndexedRefinement maintains the outer order. These additional operations
are not included in the local 9k field count.

This is a finer field-access normalization than the fringe table below.
The scalar tests, loop traversal and call/return work are not counted in
these literal field totals; the batch loop performs one iteration per
supplied hit. A whole-update machine model must account for that work too.
Function stores are heap semantics. Evaluating a chain of functional
updates as Lean closures is not claimed to have constant access time.
The indexed primitives correspond to constant-size pointer/indexed-field
operations in Section 6.1, with allocation and dictionary representation
costs requiring their own accounting. No expectation theorem is asserted.

Neither VerifiedUpdate nor CellUpdate calls these indexed programs.
IndexedUpdate now connects corrected cells and the old position view to
the seeded indexed continuation. This dependency is described below;
it does not provide the complete certificate/auxiliary-state update.

## The composed neighbor pass and 40d

NeighborOrder.refine_correct_cost is about the actual NeighborSweep.refine
definition. It traverses the supplied adjacency list, groups live vertices
through indexed ownership, transfers those members, inserts each hit cell
before its source and removes an empty miss cell. It proves the maintained
state valid and its ordered output equivalent to Partition.refine up to
permutations within cells. No new partition, hit enumeration or target
total charge is assumed as an input contract.

Let d be adjacency-list length, M the number of live hit vertices and K
the number of touched cells. The code and grouping proofs give M<=d and
K<=M. The following is a selected-primitive normalization, not an exact
machine-instruction or wall-clock count.

| Computed operation | Normalized charge |
|---|---:|
| Collect owner-labelled live neighbors | 2d+2M: lookup and loop unit for every neighbor; pair/cons for live entries. |
| Bucket grouping and final group lists | <=9M, the existing FringeGrouping normalization. |
| Maintained member transfer | 12 per moved vertex: 9 link fields, owner lookup, source/target test and owner write. |
| Outer-cell splice | 6 if the miss survives, 10 if it is removed: 5 insertion fields, optional 4 unlink fields and a branch unit. |
| Test whether the miss is empty | 2 per group: read its sentinel's next field and compare. |
| Advance the reserved-handle counter | 3 per group: read, increment and write. |

Thus the computed stage is bounded by 13d+12M+15K<=40d. Logical pair/cons
construction is counted at the declared normalized unit. Physical
allocation costs, allocator/GC latency, reclamation and certificate-node
recording are outside this theorem. Scalar work bundled into these units
is compatible with Section 6.1 up to constant factors; the coefficients
must not be equated with literal field totals or Python counters.

The input representation relates an owner map, a shared member-link heap
and the outer ordered list to ghost cell contents. Sentinels of empty
cells have default self-links. The implementation/allocator must supply or
initialize this representation. A counter above all live cell handles
proves that each new handle is fresh, and that invariant is preserved by
the pass. The theorem does not prove a bounded physical heap, recycling,
constant-width identifiers over an unbounded execution, or an allocator's
cost. These remain in the complete representation/space obligation.

Group lookup, list erasure/filtering, cell expansion and list traversal in
NeighborOrder and the representation predicates are specifications used
in proofs. NeighborSweep.refine does not execute those specification
scans. It does execute function-store accesses as its abstract indexed
primitive interface; evaluating those stores as Lean closure chains is
still not claimed to be efficient. Expected hashing remains unproved.

## Seeded indexed continuation: 40D_out+2D_in+41s+6

IndexedResume.resume executes IndexedSeed through IndexedMachine.start,
then IndexedCompletion.finish. The same computed result has correctness
and charge theorems. IndexedUpdate.update feeds it the output of
CellUpdate.correctedCells and a retained-prefix membership view derived
from the old position index. These are actual executable dependencies,
not just imports into All. Within-cell permutations are permitted, and
the continuation's stopping proof works for any selected front member.

Let R be the registered vertices outside the retained prefix, s=|R|,
D_out=sum_{v in R}|succ(v)| and D_in=sum_{v in R}|pred(v)|. The sums include
vertices that remain unreachable after completion. Both adjacency views
are assumed complete, and outgoing lists have no duplicates. The old
position index accurately describes the old complete reachable order.
No correct new suffix, parent-height certificate or desired cost is given
as an input contract.

| Computed operation | Selected normalized charge |
|---|---:|
| Seed nonempty distinct cells from their members | 7 per member, 8 per cell; at most 15s. |
| Peek front through outer and member sentinels | At most 4. |
| Test root or scan incoming neighbors until seen | At most 2|pred(v)|+2. |
| Pop front and unlink an empty cell | At most 17, including its own peek. |
| Refine, mark seen, access outgoing list | At most 40|succ(v)|+2, in addition to pop. |
| Construct one suffix entry | 1. |

The complete continuation therefore charges at most
40D_out+2D_in+26s+6. Its proof removes each popped vertex from R and charges
the final unreachable-front test to a still-remaining vertex. Adding the
computed seed gives 40D_out+2D_in+41s+6. IndexedCost.finish_linear_charge,
IndexedResume.resume_correct_cost and IndexedUpdate.update_correct_cost
refer to these same executable definitions. Fuel is at least the number
of remaining vertices in correctness statements; exhausted fuel is not
assumed to imply completion.

PrefixVisited reads an old position/cut predicate and a fresh selected
set without copying the retained prefix. It proves that marking the set
implements the abstract seen-store update. It also proves that a write to
a position outside the prefix preserves that predicate if the new index
stays outside the prefix or is absent. Expanding a seen read into these
indexed reads and Boolean/comparison operations changes normalization by
a constant factor. OrderUpdate and RankUpdate above supply position-store
maintenance in the later composed pipeline.

The literal bound excludes corrected-cell/handle preparation, mutable
certificate recording, auxiliary parent/child/level stores, retained-order
materialization, physical allocation/reclamation and representation time.
The wrapper still constructs certificate metadata with scanning views.
The ghost recorded history and full concatenated order in its correctness
statement are not executed by the indexed continuation. Thus this closes
the efficient order-continuation stage, not the expected suffix-sensitive
whole-update theorem. The abstract function stores retain the same
interpretation and limitations stated above.

## Local persistent certificate recording and storage

CertificateRecord.fork reads the existing target node and writes its two
new children and replacement event header, preserving the target's parent
and birth time. The new children receive the target as parent and the event
time as their birth time. The selected charge is 7: one bounded-record read,
three bounded-record writes, and three counter units. finishLeaf reads and
replaces a node without creating children, with charge 2. These records
have a constant number of pointer, vertex and scalar fields; this is a
record-level normalization compatible with field costs up to constants,
not the exact field count used in IndexedLinks.

CertificatePop.pop executes IndexedFront.pop, reads/tests the remaining
cell, and records either singleton completion or a pop event. Its charge
is <=17+2+8=27, including a branch unit in recording. CertificateHit.split
executes IndexedRefinement.split and records the hit event, for <=12k+19.
The old live-cell handle is supplied; lookup/maintenance of the cell map
is outside these literal charges. A hit has two children even when the
miss is empty. A singleton pop has no branch. The local procedures do not
scan the certificate, its ancestors or the retained prefix.

The representation and allocation bounds are preserved by the computed
edits. Distinct new addresses are derived from the counter above existing
records; a desired new state or desired total cost is not an input. The
partition split additionally needs a fresh partition slot, including
against empty certificate leaves. CertificateMachine now maintains that
stronger slot/map invariant over the full recording loop described below.

CertificateFootprint.Exact says stored node presence agrees exactly with
the ghost tree's handles. It is proved for initialization and preserved by
event recording and singleton completion. The allocated enumeration in
its statement is a ghost finite set, not a runtime scan. Its cardinality
equals the represented tree's node count and is <=2(n+m)+3 for a correctly
recorded complete history. This does not count partition/map storage,
physical allocator overhead, historical functional closures, or bits in
the monotone handle counter. Reclamation and reusable physical handles
remain required for the complete implementation/space theorem.

StoredCertificateWalk reads parent and birth fields from this heap. The
strict-decrease proof follows from the represented tree and exact store
footprint, both supported by the local preservation theorems. Its post-cut
cover has exactly 2e handles. StoredCertificateFringe runs the same
FringeProgram.reconstruct and derives target grouping and <=16s+8e without
compiling a dense indexed tree. The leaf-input and ordered cut-fringe
connections are now proved in StoredCut/StoredFringeProgram, described
below. VirtualRawUpdate supplies auxiliary/global-order composition in the
later pipeline; graph/cache operations and expected dictionary time remain
separate obligations.

## Complete stored continuation: 50D_out+2D_in+40s+6

CertificateCellMap represents every certificate cell slot by its actual
node handle, including empty miss leaves. CertificateMachine keeps a
counter above ALL those slots. The existing heap, partition, ownership,
map and exact-footprint invariants are input-state properties; the computed
output invariant and charge are conclusions. The executable programs do
not traverse the ghost shape, contexts or cell lists used in the proofs.

| Computed operation | Selected normalized charge |
|---|---:|
| Mapped group split and hit recording | <=12k+25: the local 12k+19, one cell-map lookup, two map writes and three slot-counter units. |
| Complete adjacency-driven recorded refinement | <=13d+12M+25K<=50d; M live hits and K touched cells satisfy K<=M<=d. |
| Mapped front pop and recording | <=30: front pop <=17, recording <=8, one empty test/read pair, one node lookup, one map write and one map branch. |
| StoredMachine.advance | <=50d+32: recorded pop/refine plus outgoing-list access and seen write. |
| StoredCompletion suffix step | Peek <=4, reachability <=2|pred(v)|+2, advance, suffix cons and time increment. |

StoredCompletion.finish executes these operations, and StoredCost bounds
its selected charge by 50D_out+2D_in+40s+6. The sets and degree sums have the
same meaning as in the indexed section above; the final failed reachability
test is charged to a remaining vertex. Sufficient fuel is proved to cover
the full suffix. StoredFinish.complete_prefix_correct_cost joins this cost
with complete valid output and an actual stored certificate equivalent to
fresh replay. Its node count and post-cut event count are also proved.
The unconditional projection theorem identifies its partition/seen state
and chosen suffix with IndexedCompletion; recording preserves that same
execution rather than describing an unrelated reference output.

This bound starts from a valid joint boundary state. It does not include
constructing that state, cutting/correcting/reclaiming the old certificate,
preparing ordered leaf handles, full initialization, or maintaining
completed-vertex leaf/rest maps and auxiliary/global-order stores.
CertificateMachine.single constructs a single represented nonempty cell
with charge <=15|C|+4; this is not a proved general boundary initializer.
Do not add the earlier IndexedSeed bound to the stored continuation and
claim it establishes joint-state construction. IndexedUpdate still calls
the earlier order-only program. The new recording operations are proved
but not directly exercised by ReferenceMain. The additional StoredMain
campaign exercises the composed stored core described above.

All charges remain abstract selected-operation counts. Node allocation is
represented by fresh indexed writes; physical allocation/reclamation time,
handle recycling/width, function-closure evaluation and expected dictionary
cost are excluded. Thus this theorem does not establish the manuscript's
expected whole-update bound or physical storage bound.

## Maintained leaf indices and input preparation

The separate leaf-index extension is now composed with the recorded
continuation. CertificateLeafMap keeps completed vertices' handles;
live vertices, including the unreachable residue, use their owner slot
and its cell-node entry. locate_correct_cost proves the returned handle
is exactly the stored leaf and charges three units: an owner read, option
branch and index read. CertificateIdentity proves the ghost shape uniquely
determined by the exact store, so all these index proofs concern the same
recorded tree used in the continuation's correctness theorem.

After the actual pop has executed, LeafMaintenance.recordDone uses its
resulting partition and the old node map/counter. Its five units are the
empty-cell read/test, old node lookup, handle choice and completed-map
write. It does not execute the pop twice. Grouped neighbor recording
preserves completed handles without additional writes. LeafCompletion's
unconditional projection theorem gives exactly the earlier stored
continuation's state and suffix, and charge equal to its charge plus five
times the computed suffix length. finish_correct_cost therefore proves
<=50D_out+2D_in+45s+6 together with complete output and maintained indices.

LeafInput.prepare enumerates the supplied vertices and uses that actual
lookup, charging three lookup units and two pair/cons units per vertex.
It proves exact preservation of the input vertex order, correct actual
leaf locations and cost exactly 5s. The next stage now identifies those
ancestor targets with the ordered cut fringe. Maintained enumeration,
boundary construction, index rebuilding and auxiliary/global-order stores
are supplied by the later composed VirtualRawUpdate pipeline. Physical
representation costs remain outside its selected charge.
ReferenceMain does not execute this extension; StoredMain now exercises
the leaf-index continuation through InitialSearch and StoredUpdate.

## Ordered stored fringe and local subtree clearing

StoredFringeProgram.reconstruct actually calls LeafInput.prepare followed
by FringeProgram.reconstruct on the persistent parent/birth fields. It
does not call CertificateIndex.compile or FringeInput.attach. StoredCut
derives cut-target semantics for arbitrary persistent handles, and
StoredFringeInput derives their ordered labels from legal stored replay.
The exact output includes both cut-root handles and the ordered member
lists. The charge <=21s+8e is the earlier 16s+8e plus the explicit 5s
leaf-input preparation. Here s is the supplied vertex enumeration's length
and e is the stored history's post-cut event count.

The program receives that enumeration as data. The correctness theorem
relates it to the old suffix followed by the stored live-cell enumeration;
this describes the old state, not a desired new fringe. Efficient extraction
from maintained order/residue stores has not yet been joined. The ghost
shape and recursive cut specifications are proof witnesses, not executed
scans. This theorem alone does not produce the corrected joint boundary
state consumed by LeafCompletion.

CertificateReclaim.clear reads a node, follows actual child handles and
deletes its node/index entries. Leaves cost four selected units: node read,
tag branch, node deletion and cell/completed-index deletion. Branches cost
three plus their children's charges: read, tag branch and node deletion.
On a valid q-node subtree the same program deletes exactly its node,
cell-slot and completed-vertex entries, preserves all outside entries, and
costs <=4q. The maintained address bound supplies sufficient fuel through
the proved parent/child ordering, without a preparatory subtree-size scan.

CertificateCollapse.collapse saves the root header before calling clear,
then restores a cell at the SAME handle with the saved parent and birth
fields. The extra four units cover the saved-header read, option/control
branch, restored node write and new cell-map write. Its same-program bound
is <=4q+4, with an exact deletion/replacement specification and outside
heap frame. CollapseView now maintains fresh slots through the computed
cut-group loop. StoredCutForest proves the maximal nonempty cut subtrees
disjoint and their node mass <=c+2e for c cut cells, supplying the structural
work bound for that loop. The resulting collapse/partition-rebuild composition
is described below; StoredBoundary adds mutable arc-edit correction in the
later composed pipeline.

Deletion here is an abstract indexed-store operation. Physical allocator
overhead, garbage collection, handle recycling/width and expected dictionary
time are not covered by these local selected charges.

## Composed stored cut restoration

StoredCutRestore.restore calls StoredFringeProgram.reconstruct and passes its
actual returned groups to CutPartition.rebuild. That procedure executes
CutLoop.execute, collects the held member lists and runs IndexedSeed.appendGroups
at the old next-slot counter. Its output joins the new partition to the
collapsed node store and maintained cell/completed-leaf indices. This is a
single computed cut-restoration procedure, not two adjacent component results.

CollapseStore and CollapseMaps derive whole-store validity, exact footprint,
cell/completed-index associations and empty-slot freshness after each collapse.
RecordedSupport derives event-subtree nonemptiness from actual recording, so
the nonempty cut-group list cannot miss a future event. CutRebuild proves the
loop's exact cut history and its cell-slot assignment. CutSeeding proves that
the actual seeded partition has exactly those contents, including empty old
slots. Thus the new joint representation is a conclusion, not an input contract.

Write c for the number of computed cut groups, q for their disjoint stored-node
mass, s for the supplied suffix/residue enumeration length and e for post-cut
events. The proof derives q<=c+2e, c<=s, and exact equality between that input
enumeration and the flattened cut members.

| Executed stage | Selected charge |
|---|---|
| Leaf lookup, memoized walks and grouping | <=21s+8e |
| Cut-group collapse loop | <=4q+8c; includes the existing collapse charge plus three view/counter units and one iteration unit per group |
| Collect held member lists | 3c; member-field access, list construction and iteration |
| Indexed member/outer-list seeding | 7s+8c |
| Logical store/result assembly | 6 |

Their sum is <=51s+16e+6. CutPartition's rebuild alone is <=30s+8e+4.
All constants use the selected primitive model described here, not literal
CPU instructions or a latency model. The theorem receives the OLD suffix/residue
enumeration; maintained extraction remains outside this charge.

The earlier StoredCutRestore seeding program starts with IndexedSeed.empty. Fresh logical maps are
constant-size constructors in this model. The proof does not establish the
physical cost of disposing of or resetting the old member/outer stores,
including any inactive records they may retain. That requires a concrete
reuse/reset/reclamation representation for that version. StoredCutReuse
below instead retains and drains the old indexed stores. Physical allocation
and handle recycling still require representation proofs. Evaluating
functional stores as Lean closure chains is not claimed to have this runtime.

The restored history is the OLD history cut at T. Applying the four arc-edit
boundary corrections and joining the state to LeafCompletion are performed
by the later StoredBoundary/StoredUpdate composition. No expected hashing, Python heap
refinement or complete suffix-sensitive update-time theorem follows from this
stage result. ReferenceMain does not execute this procedure directly;
StoredMain exercises the later composed stored core described above.

## Cut restoration reusing the indexed stores

StoredCutReuse.restore now invokes CutReuse.rebuild. It executes an actual
IndexedDrain.drain on the old partition, CutCollect.execute on the computed
cut groups, and NamedSeed.append on the collected slot/member rows. The
seeding starts with the drained member/outer stores, not IndexedSeed.empty.
There is no operation that replaces or clears the entire old indexed maps.

IndexedDrain repeatedly uses the checked front removal. A successful removal
costs at most 17 units; its loop adds one. An empty-partition probe costs two.
The supplied input list is a structural stopping budget, and the procedure
stops early when the partition is empty. No retained-prefix scan or preliminary
member-count scan is executed. IndexedDrainBound derives the sufficient budget
from old-state validity: distinct active cell slots belong to the certificate,
their total member count is at most its old fringe mass, and that fringe is
included in the supplied suffix/residue enumeration. The same drain therefore
returns a valid empty partition for <=18s+2.

CutCollect performs the proved collapses and records each actually chosen
fresh slot with its held members. Its heap output equals CutLoop's output;
its charge is CutLoop's charge plus 5c. Those five selected units cover the
slot read, member-field access, pair/cons construction and result assembly.
NamedSeed uses the explicit slots, allowing nonconsecutive identifiers. Its
freshness, positivity, member uniqueness and empty-input conditions are
derived by the restoration caller. It costs 7s+6c: the existing per-cell
insertion charge plus one loop unit, without a fresh-slot counter increment.

The complete bound is obtained from <=18s+2 for draining, <=21s+8e for stored
fringe discovery, <=4q+13c for collapse/row collection, 7s+6c for named seeding,
and six assembly units. With q<=c+2e and c<=s this is <=69s+16e+8.
This coefficient includes work omitted by the earlier logical fresh-map
constructor; it is not a measured slowdown or a latency comparison.

restore_correct_cost proves exact cut history and the joint representation
for that SAME procedure. stored_projection separately proves exact equality
of its certificate heap, cell-node map, completed index and next-slot counter
to the earlier restoration's fields. Its linked partition may retain different
inactive records, so full raw-state equality is neither asserted nor needed.

This removes the whole-map reset dependency from the reused-store procedure.
It does not settle physical allocation, deletion of inactive records, handle
recycling/width, total stored space, expected hashing, maintained enumeration,
initialization/dispatch or whole auxiliary/global-state composition. The source-level
charge still denotes indexed primitives, not evaluation of Lean closure chains.
Neither adapter executes the standalone StoredCutReuse variant; StoredMain
executes StoredUpdate's pending-cut variant, which uses the same draining
and named-seeding components.

## Computed local boundary correction

BoundaryProgram.repair calls BoundaryLocate.locate and BoundaryLocal.surgery
on the returned handle/event. It does not evaluate a tree context or scan
retained nodes. The held-row input is the active cut fringe; its equality to
the view is a representation relation, not a supplied desired correction.
BoundaryClassified derives hit/miss classes from recorded replay. Actual
parent inspection determines whether the head's leaf belongs to the last
retained pivot's event. No ancestor-match or input-side condition is an
uninstantiated field of the final recorded_repair_correct_cost theorem.

Let s be the held fringe's member count and c its number of nonempty rows.
Member search counts <=2k+1 for k tested members, row search <=2s+4c+1,
and slot lookup <=2c+1. Indexed leaf/parent target selection charges 6;
event reading charges <=4c+10, including at most two held-row lookups.
Location and assembly therefore charge <=2s+8c+22. The list edit charges
<=3|C|+5; local clearing and rebuilding, including both leaf indices,
charge at most 3|C|+46 together. The affected fragment has at most three
nodes, a fact derived from its interpreted event. The program then adds
three assembly units. Since |C|<=s and c<=s, the combined bound is 13s+71.

These are selected dictionary/node/list primitives and fixed control or
assembly bundles, compatible with the paper's model up to constant factors.
They are not an exact CPython instruction count, closure-evaluation cost,
physical allocator latency, or expectation theorem. The temporary H++M in
the split-case proof is ghost cell content, not an executed concatenation.
The actual program edits held lists, clears the one- or three-node fragment,
and installs the computed cell/event at its old root with fresh cell slots.
Its output rows describe only that fragment. Complete held-row splicing,
partition seeding and continuation composition are not part of this bound.
ReferenceMain does not execute this procedure. StoredMain now exercises
the boundary edits through the composed stored core described above.

## Exact normalization used by 16s+8e

Write s = input.length and e = EventCharge.laterEvents T stored. The
procedure receives existing leaf handles and parent/time accessors.

| Computed stage | Charge in FringeProgram | Relationship to Section 6.1 |
|---|---|---|
| Walk stops at the cut | 1 | One birth-time/cut predicate access. Reading a field and comparing it are bundled into one normalized operation. |
| Walk stops at a cached ancestor | 2 | Cut predicate plus one memo lookup returning an option. |
| Uncached ascent | 4 plus recursive charge | Cut predicate, memo lookup, parent access, memo write. |
| Add to an existing group | 5 | Seen and bucket reads, seen and bucket writes, bucket cons. The model writes seen even when already true. |
| Create a new group | 6 | The preceding five plus a cons on the key list. |
| Final groups | 2 per group plus 1 per member | Reverse keys, produce group headers, reverse bucket entries. Header output bundles a bucket access and pair/cons construction. |
| Extract and pair inputs | 3 per input | Two maps extracting input fields and one zip pass. Each list-element transformation is a normalized unit. |

The proof bounds walks by 4(s+2e), grouping by 9s and input passes by 3s.
Their sum is 16s+8e. These coefficients are bounds in this declared
normalization, not exact field-level RAM instruction counts. The named
operations each take a constant number of the pointer, dictionary and
list operations assumed by Section 6.1. Thus the models are compatible for
the asymptotic fringe charge up to constant factors; their exact units
are not identical. Scalar control, stack/result allocation and instrumented
charge arithmetic are not individually counted as machine instructions.
Preparing the handle input by enumerating the maintained suffix/residue and
reading the stored leaf dictionary contributes a further O(s) operations
under Section 6.1's assumptions. This preparation is not included in the
literal 16s+8e coefficient; the procedure starts with that input supplied.

Function stores specify dictionary primitives. Evaluating them as chains
of Lean closures is not asserted to be constant time. CertificateIndex.compile
and FringeInput.attach specify the stored views and would scan if evaluated
directly; construction/maintenance of those views is excluded from this
standalone stage. The later persistent-certificate and maintained leaf-index
programs above supply actual stored views in the composed update. Likewise,
expected hashing costs are a representation assumption in the manuscript,
not a probability or expectation theorem in this Lean development.

## What the benchmark tracer actually measures

check_fringe_scale.py wraps the maintainer's imported fringe_at entry points,
then invokes the ORIGINAL lex_cert.fringe_at under sys.settrace. The trace
observes that function and its original nested live_cell/add functions.
It does not run Lean. A full-tree audit of event counts runs outside the
traced procedure and is not part of the numerator. COUNTS.csv records the
actual production calls, including visits, dictionary/list accesses and
parent/time accesses at the explicit sites in SUMMARY.json.

For example, Python tests `k in memo` and then reads `memo[k]` on a hit,
while the Lean normalization uses one option-returning lookup. Python
collects an explicit path and appends to output groups; the Lean procedure
uses recursion and reversed cons lists. The tracer also counts leaf and
order lookups; the Lean program receives handles and separately charges its
field-extraction passes. Allocation is reported separately in the tracer.
Consequently the two numerical charges cannot be equated.

analyze_fringe_scale.py computes the requested descriptive ratio of the
traced Python selected-primitives numerator to 16s+8e. It reports unweighted
per-call minimum, median and maximum globally and per configuration.
RATIOS.json, RATIOS.csv and RATIOS.md are derived from the unchanged 21,704
call records and verify agreement with all compressed source records.
This normalization does not establish tightness of the Lean constants for
Python, even if an observed ratio were close to one. It also supplies no
expected-time or whole-update bound.

## Slice marking and numerical annotation counts

SliceMarkProgram.collect visits one tree constructor per recursive invocation.
A pop branch emits its own marker and visits only its right subtree; its
selected left leaf is accounted for by that marker. Root/hit branches visit
both children using a tail accumulator. program adds one inspection for
first-marker normalization. visits is at most Size.nodes stored + 1.

emitted counts one fixed-size Mark/list-cons construction pair each time one
is constructed. It includes the replacement root pair, even though the first
raw marker is discarded, and equals order.length + 1 for a complete recorded
order. The raw tree in a marker is the existing source value. The code performs
no recursive copy or selected-leaf scan. Fixed-size Result construction and
constant control/field/arithmetic work occur per invocation, so these counts
normalize to Section 6.1 primitives up to constant factors. They do not count
physical Python allocation, reclamation, bit-level arithmetic or latency.

SpanAnnotation.annotate visits every original certificate constructor exactly
once, constructs one SpanTree node and fixed-size result per visit, and reads
the left result's upper boundary to start the right child. It does not call
project, Size.nodes or list concatenation in its executable definition. The
interval meaning and node count are proved for this same procedure. The count
is Size.nodes stored, before any inclusion-tree output construction.

These are separate projection stages. Full ordered inclusion-tree construction
and the cost of a composed slice-tree projection are not yet proved. The
maintainer comparison campaigns do not execute these new projection programs.

## Ordered slice projection

ProjectionProgram.run uses two passes over certificate structure and a pass
over the emitted slice forest. The accumulator constructs child/sibling links
without enumerating member sets or appending output lists. Root correction
comes from replay-derived RootForm; no desired inclusion tree or interval
list is supplied. The final pass reads each temporary mark's vertex and emits
a vertex-only forest, discarding event/time/source fields.

ProjectionCost charges annotation visits/constructions as one combined
constant-work unit, collection visits, selected-node constructions, erasure
visits and erased-node constructions, plus one final step. The literal bound
6 * certificate-node-count + 2 uses those units. The bound without an additive
term is 8 * certificate-node-count. Under the word-RAM field representation,
each unit costs a fixed constant number of instructions/word writes; neither
bound is a CPython latency or allocation-byte theorem. No dictionary access
or probabilistic cost is needed by this projection.

Certificate size gives the further bound 12 * (|V| + |E|) + 20 in the
same units. LeafConvention additionally visits 2 * slice-node-count + 1
cases and constructs 2 * slice-node-count nodes for the conventional
first-vertex-leaf view. Its total charge is 4 * slice-node-count + 1.

The interval convention is [lower,upper) with zero-based endpoints. It
corresponds to inclusive positions [lower+1,upper] in the paper. Membership
enumeration functions and family/set predicates occur in specifications
and proofs, not in the executed projection. The rooted-star enumeration
remark is now covered by StarGraph, StarCount and StarEnumeration.

## Explicit rooted-star enumeration charge

The family is the actual star E u v = decide(u=0 and 0<v and v<n), n>0.
Complete order, recorded certificate and ProjectionProgram output are
computed/derived. StarGraph identifies every ordered output slice.
StarCount proves n(n+1)/2 actual member occurrences; recorded_member_bound
proves at most n^2 for any valid recorded projection on n registered vertices.
These counts do not cost evaluation of family/contents specifications.

StarEnumeration.program is a separate explicit enumerator. copy constructs
a fresh member list recursively; program copies each suffix and constructs
their outer list. Its body performs no family search, set scan, List.length
evaluation or list append. Units are one copy/program case visit (including
empty cases), one member-list constructor, and one outer-list constructor.
Fixed-result fields add constant work per visit. Counts are respectively
n(n+1)/2+2n+1, n(n+1)/2 and n. Total charge n^2+4n+1 lies between n^2 and
6n^2 for n>0.

actual_program derives exact equality with the actual projection's member
lists. enumeration_correct_cost checks output and charge for that same
program. Constructor units normalize to fixed-word output writes up to
constant factors in the paper's RAM model; they are not CPython allocation
or garbage-collection times. They differ from the maintainer's selected
primitive set. No new main-update runtime or physical-space claim is made.
The un-memoized actual-star ancestor-walk claim is checked by the later
StarTree/StarWalk/StarWalkCost packet described below.

## Actual-star ancestor-walk units

StarWalk.plain performs one cut/birth test per visit and, when later than
T=1, one parent read and recursive call. Its visit counter includes the
stopping node. StarWalkCost.independent performs each call with no shared
memo, then collects its answer and adds its visits. A batch adds linear
outer traversal/output work, which does not change the quadratic lower
or upper bound for n>=2.

The actual star's certificate is derived by StarTree.certificate_formula,
not supplied. CertificateIndex.forest_member instantiates every used parent
and birth field from actual indexed nodes. all_sizes_start_vertices gives
exactly the computed post-root vertex order. all_sizes_exact counts
n(n-1)/2+n-2 independent visits. all_sizes_memoized_linear gives <=3n-5
memoized visits on the same handles, and same_ancestor_answers proves the
answers agree. The n-2 post-cut event count is also derived.

A visit has fixed field/control work in the stored-access model. These
statements do not cost evaluating enumerate/forest specification functions,
or establish their physical implementation, allocation/GC latency, or
expected dictionary costs. The existing maintained reconstruction pipeline
has separate preparation and stored-access proofs. No comparison campaign
executes these new star routines; their evidence is the Lean proof check.

## Event-tree checker: actual replay, extraction and comparison

The 81-declaration packet ends at VerifierSuite.results. NamedInitial calls
initialization once, then follows the supplied order using StoredFocus and
StoredMachine.advance. History.run is only the specification; no ghost
Shape or cells are runtime arguments. RootHeader derives handle 1 at
initialization and preserves its parent/birth fields and allocation bound.
RootIdentity identifies that root using the exact stored footprint.

IndexedRead follows actual member links; StoredExtract reads actual node
records and those links. GraphMeasure computes the traversal fuel in a
charged pass over vertices and adjacency rows. StoredReadModel proves that
the extracted tree is equivalent to that same replay. TreeBagCompare checks
leaf permutations, including multiplicity, using indexed counts.
TreeCompare compares kind, time, exact cache annotation and children.

NamedVerifier.check accepts iff the candidate event tree is History.Equiv
to the canonical history. Its selected charge is <=80m+115n+8W+77, for
W=TreeCompare.weight candidate: node/cache/cell payload size. It is linear
under the promised W=O(n+m) input size. RootedOrder is a hypothesis, matching
def:ptree's domain of F(sigma,G); arbitrary alleged orders are not validated.
Supplied cached leaf/rest pointer maps are not inputs and are not checked.

The SAME positive result entails:
- VerifierOrder.recover returns the supplied order, with structural
  visit/emission and charged mapping count <=5*nodes+2.
- FringeOutput.query returns the partition after order.take T for every T,
  cellwise up to member permutation, with <=12W units. Each collapsed
  subtree is collected once; member copying is counted.
- ProjectionProgram produces the proved ordered slice tree with slice,
  interval, root and nearest-inclusion semantics and <=12(n+m)+20 structural
  units.

Selected indexed-operation counts and recovery structural counts match
the paper's RAM primitives only up to constant factors. They do not prove
physical function-store evaluation, hashing expectation, allocation,
storage/word width or Python execution. The manuscript traversal-size
convention and supplied-map interface still need reconciliation.
prop:verify remains partial in FULL_VERIFICATION_GOAL.md. The unchanged
comparison adapters do not execute this new checker/recovery packet.


## Complete supplied-certificate checker

The 48-declaration extension ends at CandidateCertificate and CandidateBounds.
A finite input contains an identity-preserving tree, actual supplied leaf/rest
entries, and residue. CandidateIds checks positive distinct handles;
CandidatePopulate reads the actual nodes to construct expected maps.
RawMapCheck indexes finite entries and checks the complete key bags and
values, rejecting duplicates and extra keys as well as missing entries.
A stored None value differs from absence. CandidateRest derives the rest
domain from actual recorded pop shapes; leaf entries include the residue.

CandidateForget charges the input conversion. The combined selected bound
is <=80m+125n+10q+54W+8L+8R+4U+120, where q is order length, W is candidate
node/cache/cell payload size, L/R are supplied map-entry counts and U is
supplied residue length. CandidateBounds proves q<=n and, for W and
L+R+U <=K(n+m+1), gives <=(62K+135)(n+m+1). No total-cost hypothesis is used.
The SAME positive result gives equality of the complete maps and the three
recoveries of VerifierSuite. The candidate's handles may be renamed
consistently; map values are checked against its own corresponding nodes.

This remains a valid-order, selected-operation theorem. Physical dictionary
execution, hashing expectation, allocation/recycling/word width and Python
state refinement remain open. Parser/IO code is comparison infrastructure.
The direct Python comparison checks actual maps/residue with bijective
handle renaming: 4,237 originals and 54,299 mutations, 58,536 requests.
Its counters are Lean selected units, not Python latency measurements.
Fresh primary proof/kernel and comparison reports are required for this
registration. The entire-paper goal remains active.
