# Full node and edge tree-state joins

This packet implements the four full `PaperTreeEdits` node/edge operations,
as a necessary D1/S03/S04 dependency of `LEX:thm:complexity`,
`LEX:extra:child_index`, `LEX:lem:correction` and
`LEX:complexity:probability`. [The card](TREE_STATE_CARD.md) fixes its exits.
The existing parent/level/prepare/reparent/assign/cleanup and first-hit/head/
boundary joins remain to be composed; this is not the whole-update theorem.

## Runtime state and source invariants

The runtime procedures take three actual dictionary tables (children, real
roots and scalars), native child/root pointer RAM, bounded labels and a seed.
They never take a source tree, ghost row lists, desired post-state or claimed
cost. `Records`, `Cursors`, `Rep` and the related source tree are proof views.
Native heap/payload functions describe RAM contents. A functional post-state
describes in-place memory updates; it does not copy a heap/table into a word.

The source is exactly `PaperTreeEdits.addNode`, `removeNode`, `addEdge` and
`removeEdge`. Complete source child/root/scalar fields are joined. The proof
derives all post dictionary models and common cursors, the joint represented
source state, exact returned native memory and bounded post-fields. It also
preserves `CircularTree.Related` and the full `VirtualTree.Model` through the
original semantic correctness theorems. No desired next invariant is a premise.

The node and edge operations have the source's genuine semantic preconditions.
Creation requires an absent vertex. Removal requires an isolated dummy root
child. Attachment requires a dummy child and a present target parent; detachment
requires the existing real parent edge. Callers in the active procedure must
derive these conditions from their existing source invariant, as before.

## Initialization is derived, not assumed cheap

`absent_init` obtains the absent vertex's lack of children from the old
`VirtualTree.Model`, transfers it through old parent ownership, and applies
the proved empty-owner identity. Thus the original child-row initialization
is a source no-op. The word procedure fuses that no-op away and executes the
actual append/erase plus actual scalar metadata requests. This equality is
specific to a proved empty row; it is not a constant-cost arbitrary clearing
operation. The original source definitions and their frozen evidence remain.

## Executed branches and costs

Node creation/removal executes the accepted child append/erase and scalar node
client. Root entries are framed. Edge attachment/detachment has both original
branches: a real-root row append/erase, or a child transfer followed by the
actual raw-parent write. Other scalar fields and the unused table are framed.
Transferred row models and count room are derived by the accepted row client.

Every constituent dictionary execution and native pointer operation is charged
by its existing full meter. The wrapper adds 128 fixed words for constant table
dispatch and fixed-field state/native result updates. Returning the described
RAM state allocates no copy of its contents. There is no uncharged variable scan.

Each full node or edge procedure has retained-seed mean at most 16,777,216
units. Lean writes this as that constant times `PaperAffineHash.samples width`
in finite-sum notation. This includes both executed tables and wrapper work,
not merely their request count. Logical records/cursors and native input are
common to the seed family; physical dictionary states can reflect their entire
earlier history and depend on that seed. Tables may share their retained seed:
linearity needs no inter-table independence. The theorem is for the SAME full
execution whose complete state and source invariant are proved.

`client_growth` separately derives an actual client's logical-record growth
from its request count and the old dictionary invariant. This supplies later
composition's capacity reasoning without assuming a desired next record size.
It does not replace the simultaneous model-space/reclamation proof.

## Remaining domains and composition

Input labels/keys, native fields, frontier margins, scalar increment room and
dictionary record room are explicit local domains. Global history instantiation
and simultaneous live/inactive/transient/scratch/migration storage remain D4.
Three tables still require their actual aggregate space count. Scalar tag 8
and grouping's tag-8 scratch entries stay in separate tables, as the prior
scalar model requires; this packet proves no frame for a colliding key.

The next D1 step reuses these full operations in parent/level queries,
prepare/reparent/assign/cleanup, then lazy first-hit/head/boundary execution.
Do not redo indexed rows or scalar node metadata. D2/D3 SAME active/all-entry
composition, corrected component accounting, ordinary BFS S05-S07 and final
S08 retain their exits. No Python, interpreter, ABI, compiler, packaging or
concrete host-allocation proof gate is added.
