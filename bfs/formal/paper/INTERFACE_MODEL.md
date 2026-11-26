# Mathematical projection and undirected interfaces

This card establishes `LEX:prop:proj` and `LEX:lem:undirected` within
`S01.model` / `S02.interfaces`. It also checks the certificate verifier's
semantics on its stated domain and refutes the former optional
component-rebuilding budget. It does not close the full verifier cost,
dynamic update time, component-maintenance accounting or either whole paper.

## Projection: the same output and its operation bound

[PaperProjectionMachine](PaperProjectionMachine.lean) runs three terminating
structural passes: annotate selected-leaf intervals; select root/pop/singleton
slice nodes using a tail accumulator; erase the temporary marks. Selection
passes the sibling tail through recursive calls, so it does not repeatedly
append an accumulating forest. It skips pop-left subtrees. No pass enumerates
a cell's member list or computes a slice by enumerating its members.

The abstract machine uses shared tree references and fixed-field tagged
records. Scalar/tag tests, bounded arithmetic, field reads/writes, calls and
returns cost a word operation; constructing a record costs one allocation
operation plus its field stores. The local expressions `annCell` through
`eraseNode` give fixed allowances for those operations, each at most 64.
Recursive calls add their actual allowances. This is mathematical
record-machine allocation, not host allocation or a garbage-collector model.
The input has already been supplied as a record tree; materializing an
unrelated ghost tree from an indexed heap is not assigned zero cost.

The input's labels are atomic word handles, not arbitrary values manipulated
by a free callback. A tree reference is shared rather than recursively copied
when placed in an annotation/mark. Erasure specializes to the `vertex` field
read. The bounded-word interpretation requires room for input/output handles
and interval indices through the selected-leaf count (at most input nodes).
Annotations count these indices exactly. Cost/visit instrumentation is ghost
accounting; it does not require a machine word large enough for an unbounded
execution history. The separate global dynamic-machine word/address theorem
remains open.

`annotate_correct`, `collect_correct`, `root_correct` and `erase_correct`
prove equality of the entire corresponding reference result and the pass
allowance. `project_same` proves exact output equality. `project_words`
derives `words <= 256*nodes+128`; the complete canonical projection theorem
`PaperProjection.projection_correct_words` gives `words <= 384*nodes` since
every certificate has a node. Root form and pop validity follow from the
canonical replay-equivalence input; they are not desired-output or cost
contracts. The bound contains all three passes and fixed setup.

`ProjectionCost.Represents` states root coverage, exact interval membership,
selected-vertex order, ordered children and the nearest strict-inclusion
hierarchy. The intervals are zero-based half-open `[lo,hi)`, corresponding to
the paper's one-based closed positions `[lo+1,hi]`. The root is `[0,|R|)`.
The output discards hit metadata and unselected/empty remnants; singleton
pops have singleton intervals. Existing `ProjectionCorrect` and
`ProjectionCost.recorded_projection` establish these semantic clauses, and
the new procedure computes exactly that projection.

The freshly checked `StarEnumeration.enumeration_correct_cost` identifies
the actual rooted-star slices and their explicit materialization. Member
writes equal `n*(n+1)/2`, with total selected work `n*n+4*n+1`, between `n*n`
and `6*n*n` for positive n. Thus implicit intervals, rather than explicit
slice sets, are essential for the linear projection claim.

## Undirected concatenation and the corrected extension

`PaperProjection.component_concatenation` establishes the literal
`lem:undirected` equivalence for a finite duplicate-free closed symmetric
graph. Every block is rooted at its first vertex and covers exactly its
reachable component. `arbitrary_component_order` proves that permuting the
blocks is valid. Empty graphs/orders are included.

The former optional split/merge paragraph claimed that rebuilding affected
components costs no more than the rooted suffix bound. That claim is false.
[PaperComponentPath](PaperComponentPath.lean) uses the actual Boolean path
graph and `Dynamic.update`. On `0,...,n+1`, deletion of the last undirected
edge first removes `n -> n+1`. The rooted suffix is `[n+1]`; its actual
remaining outgoing row is `[n]`, and its incoming row is empty. Its suffix
measure is 2. Vertex `n+1` is then unreachable, so deleting the reverse arc
has an unreachable tail. The remaining root component has n+1 vertices.
`no_uniform_rebuild_bound` proves that no constant bounds that component's
vertex count by the first update's suffix measure. This refutes the proposed
from-scratch rebuilding charge, not every possible dynamic algorithm.

The ignored manuscript now charges connectivity discovery/registry and
component rebuilding separately. Rebuilding is O(n_C+m_C) once the affected
component vertex and edge lists are supplied. Discovery is not assumed free.
The main directed rooted theorem and the connectivity-preserving two-arc
reduction remain unchanged. The corrected component-accounting target stays
open. [The correction receipt](INTERFACE_MANUSCRIPT_CORRECTION.json) preserves
before/after hashes; the original and corrected manuscript remain in the
ignored paper folder. No manuscript copy is in a public recovery archive.
No TeX engine was available locally or on `.111`; this source correction has
not yet been rendered into a new PDF.

## Verifier domain and the remaining cost task

The paper's `prop:verify` assumes a supplied replay-valid order on exactly R.
`PaperProjection.supplied_valid_order_verifier` checks the complete candidate
tree together with its exact leaf/rest maps and residue multiplicities on
that domain. The freshly checked `CandidateCertificate`, `CandidateBounds`
and recovery dependencies retain their exact statements. Their selected
counters do not prove every RAM operation constant-time.

Independent recognition of an allegedly valid order is not required by this
proposition. The older ledger's demand to remove that hypothesis is retained
as historical text and explicitly superseded by the current domain
clarification. Full normalization of the verifier/recovery procedures to the
stated O(n+m) / O(|F|) machine bounds remains a genuine task. In particular,
key lookup, replay/refinement, comparison and output traversal must have their
actual costs paid; neither membership scans nor supplied-valid-order replay
may inherit the desired total bound by assumption.

## Evidence

The full-fresh interface baseline 01 checks 389 modules / 2,080 declarations.
It imports the additional legacy projection/verifier/component dependencies;
it contains no new cost/projection/path implementation. Accepted interface
attempt 04 checks 392 source-bound modules / 2,111 theorem declarations.
All 36 paper modules compile afresh. The 356 unchanged migrated dependencies
reuse only baseline-01 objects, with exact source and all three object hashes
checked against its full-fresh pass. A fresh imported-kernel replay includes
all actual roots and generated type/axiom audit roots. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.

Attempts 02 and 03 stopped on proof-script elaboration/arithmetic or strict
unused-simp warnings. No statement was weakened and no linter disabled.
First/final code-only source ZIPs, intermediate changed proof bytes, manifests
and raw diagnostics preserve all inputs. The unchanged driver hash is bound
in every launch receipt. No build cache was retrieved. Existing source-hash
receipts and the three previously accepted claim closures remain unchanged.
